#!/usr/bin/env python3
"""Materialize and verify Lean 4.37.1 library dependencies from manifest.json.

Supports:
- Full git checkouts with base 4.37.1 patches and optional Stat-Lean patches
  (statlib, StatLean, FormalSLT), verifying commit SHAs, base port tree SHA-256,
  pristine/ported file SHA-256s, and verbatim LICENSE SHA-256.
- Narrow optional Lake packages materialized strictly to verified module closures
  from pinned upstream source tarballs (BrownianMotion, ProbabilityApproximation,
  Cutfast), verifying every pristine file SHA-256, applying zero-fuzz patches,
  verifying every ported file SHA-256, writing reviewed lakefile.toml and
  lean-toolchain, and preserving verbatim LICENSE texts.
- Optional read-only local mirror directory (--mirror-dir / LEAN_SOURCE_MIRROR_DIR)
  containing bare/cloned git repos or pinned tarballs; all digests are verified
  regardless of source.
- Read-only verification mode (--check-only) that validates an existing deps tree
  without modifying any file.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import urllib.request
from pathlib import Path

TOOLCHAIN_DIR = Path(__file__).resolve().parents[1]
MANIFEST_PATH = TOOLCHAIN_DIR / "manifest.json"
LEAN_TOOLCHAIN_TEXT = (TOOLCHAIN_DIR / "lean-toolchain").read_text(encoding="utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def run(cmd: list[str], cwd: Path | None = None, input_bytes: bytes | None = None) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    env.setdefault("GIT_OPTIONAL_LOCKS", "0")
    proc = subprocess.run(cmd, cwd=cwd, input=input_bytes, capture_output=True, env=env)
    if proc.returncode != 0:
        sys.stderr.write(f"Command failed ({proc.returncode}): {' '.join(cmd)}\n")
        if proc.stdout:
            sys.stderr.write(proc.stdout.decode("utf-8", "replace"))
        if proc.stderr:
            sys.stderr.write(proc.stderr.decode("utf-8", "replace"))
        raise SystemExit(proc.returncode)
    return proc


def compute_git_lean_tree_sha256(repo_dir: Path) -> str:
    """Match the kit's ports.sha256 digest over git-tracked *.lean files."""
    files = run(["git", "ls-files"], cwd=repo_dir).stdout.decode("utf-8").splitlines()
    lean_files = sorted(f for f in files if f.endswith(".lean"))
    lines = []
    for rel in lean_files:
        digest = sha256_file(repo_dir / rel)
        lines.append(f"{digest}  {rel}\n")
    return sha256_bytes("".join(lines).encode("utf-8"))


def verify_patch_hash(patch_meta: dict) -> Path:
    patch_path = TOOLCHAIN_DIR / patch_meta["path"]
    if not patch_path.is_file():
        raise SystemExit(f"Missing patch file: {patch_path}")
    got = sha256_file(patch_path)
    if got != patch_meta["sha256"]:
        raise SystemExit(f"Patch SHA-256 mismatch for {patch_meta['path']}: got {got}, expected {patch_meta['sha256']}")
    return patch_path


def apply_patch(target_dir: Path, patch_path: Path, strip: int = 1) -> None:
    run(
        ["patch", "--fuzz=0", "-d", str(target_dir), "--batch", "--forward", f"-p{strip}"],
        input_bytes=patch_path.read_bytes(),
    )


def verify_license(target_dir: Path, lib: dict) -> None:
    lic_path = target_dir / "LICENSE"
    if not lic_path.is_file():
        raise SystemExit(f"Missing verbatim LICENSE in {target_dir}")
    got = sha256_file(lic_path)
    if got != lib["license_sha256"]:
        raise SystemExit(f"LICENSE SHA-256 mismatch for {lib['id']}: got {got}, expected {lib['license_sha256']}")
    ref_lic = TOOLCHAIN_DIR / lib["license_file"]
    if sha256_file(ref_lic) != lib["license_sha256"]:
        raise SystemExit(f"Central license file mismatch for {lib['license_file']}")


def expected_stamp(lib: dict, include_optional: bool) -> dict:
    patches = list(lib.get("base_patches", []))
    if include_optional:
        patches.extend(lib.get("optional_patches", []))
    return {
        "id": lib["id"],
        "commit": lib["commit"],
        "materialization": lib["materialization"],
        "include_optional": include_optional,
        "license_sha256": lib["license_sha256"],
        "patches": patches,
        "lakefile": lib.get("lakefile"),
        "lean_toolchain": LEAN_TOOLCHAIN_TEXT.strip(),
    }


def check_git_full(target_dir: Path, lib: dict, include_optional: bool) -> None:
    if not (target_dir / ".git").exists():
        raise SystemExit(f"Missing git checkout at {target_dir}")
    actual_sha = run(["git", "rev-parse", "HEAD"], cwd=target_dir).stdout.decode("utf-8").strip()
    if actual_sha != lib["commit"]:
        raise SystemExit(f"{lib['id']} HEAD mismatch: {actual_sha} != {lib['commit']}")
    verify_license(target_dir, lib)
    if include_optional and lib.get("ported_sha256"):
        for rel, expected in lib["ported_sha256"].items():
            got = sha256_file(target_dir / rel)
            if got != expected:
                raise SystemExit(f"Ported hash mismatch for {lib['id']}/{rel}: {got} != {expected}")
        if lib.get("expanded_port_lean_tree_sha256"):
            got_tree = compute_git_lean_tree_sha256(target_dir)
            if got_tree != lib["expanded_port_lean_tree_sha256"]:
                raise SystemExit(
                    f"Expanded port tree hash mismatch for {lib['id']}: {got_tree} != {lib['expanded_port_lean_tree_sha256']}"
                )
    elif lib.get("base_port_lean_tree_sha256"):
        got = compute_git_lean_tree_sha256(target_dir)
        if got != lib["base_port_lean_tree_sha256"]:
            raise SystemExit(
                f"Base port tree hash mismatch for {lib['id']}: {got} != {lib['base_port_lean_tree_sha256']}"
            )
    stamp_path = target_dir / ".materialize-stamp.json"
    if not stamp_path.is_file():
        raise SystemExit(f"Missing stamp file {stamp_path}")
    if json.loads(stamp_path.read_text(encoding="utf-8")) != expected_stamp(lib, include_optional):
        raise SystemExit(f"Stamp mismatch for {lib['id']} at {stamp_path}")


def materialize_git_full(
    deps_dir: Path,
    lib: dict,
    include_optional: bool,
    mirror_dir: Path | None,
    force: bool,
) -> None:
    target_dir = deps_dir / lib["dir_name"]
    stamp_path = target_dir / ".materialize-stamp.json"
    want = expected_stamp(lib, include_optional)

    if not force and stamp_path.is_file():
        try:
            if json.loads(stamp_path.read_text(encoding="utf-8")) == want:
                check_git_full(target_dir, lib, include_optional)
                print(f"[ok] {lib['id']} already materialized at {lib['commit'][:12]}")
                return
        except Exception:
            pass

    src = lib["repository"]
    if mirror_dir is not None:
        for cand in (
            mirror_dir / lib["dir_name"],
            mirror_dir / f"{lib['dir_name']}.git",
            mirror_dir / lib["id"],
            mirror_dir / f"{lib['id']}.git",
        ):
            if (cand / ".git").exists() or (cand / "HEAD").is_file():
                src = str(cand)
                break

    if not (target_dir / ".git").exists():
        if target_dir.exists():
            shutil.rmtree(target_dir)
        run(["git", "clone", "--no-checkout", src, str(target_dir)])
    else:
        run(["git", "fetch", "--all", "--tags"], cwd=target_dir)

    run(["git", "reset", "--hard", lib["commit"]], cwd=target_dir)
    run(["git", "clean", "-fd", "-e", ".lake"], cwd=target_dir)

    actual_sha = run(["git", "rev-parse", "HEAD"], cwd=target_dir).stdout.decode("utf-8").strip()
    if actual_sha != lib["commit"]:
        raise SystemExit(f"{lib['id']} HEAD mismatch: {actual_sha} != {lib['commit']}")

    # Drop upstream lake-manifest.json so Lake resolves against the root mathlib v4.37.1 pin.
    lm = target_dir / "lake-manifest.json"
    if lm.exists():
        lm.unlink()

    for pm in lib.get("base_patches", []):
        apply_patch(target_dir, verify_patch_hash(pm), strip=1)

    if lib.get("base_port_lean_tree_sha256"):
        got_tree = compute_git_lean_tree_sha256(target_dir)
        if got_tree != lib["base_port_lean_tree_sha256"]:
            raise SystemExit(
                f"Base port tree hash mismatch for {lib['id']}: {got_tree} != {lib['base_port_lean_tree_sha256']}"
            )

    if include_optional and lib.get("optional_patches"):
        for rel, expected in lib.get("pristine_sha256", {}).items():
            got = sha256_file(target_dir / rel)
            if got != expected:
                raise SystemExit(f"Pristine hash mismatch for {lib['id']}/{rel}: {got} != {expected}")
        for pm in lib["optional_patches"]:
            # Optional Stat-Lean patches have paths like a/StatLean/... matching target_dir layout.
            apply_patch(target_dir, verify_patch_hash(pm), strip=1)
        for rel, expected in lib.get("ported_sha256", {}).items():
            got = sha256_file(target_dir / rel)
            if got != expected:
                raise SystemExit(f"Ported hash mismatch for {lib['id']}/{rel}: {got} != {expected}")
        if lib.get("expanded_port_lean_tree_sha256"):
            got_exp = compute_git_lean_tree_sha256(target_dir)
            if got_exp != lib["expanded_port_lean_tree_sha256"]:
                raise SystemExit(
                    f"Expanded port tree hash mismatch for {lib['id']}: {got_exp} != {lib['expanded_port_lean_tree_sha256']}"
                )

    verify_license(target_dir, lib)
    stamp_path.write_text(json.dumps(want, indent=2) + "\n", encoding="utf-8")
    print(f"[materialized] {lib['id']} at {lib['commit'][:12]} (optional={include_optional})")


def check_tarball_subset(target_dir: Path, lib: dict) -> None:
    verify_license(target_dir, lib)
    lf_meta = lib["lakefile"]
    lf_src = TOOLCHAIN_DIR / lf_meta["path"]
    if sha256_file(lf_src) != lf_meta["sha256"]:
        raise SystemExit(f"Central lakefile hash mismatch for {lf_meta['path']}")
    if sha256_file(target_dir / "lakefile.toml") != lf_meta["sha256"]:
        raise SystemExit(f"Materialized lakefile.toml hash mismatch for {lib['id']}")
    if (target_dir / "lean-toolchain").read_text(encoding="utf-8").strip() != LEAN_TOOLCHAIN_TEXT.strip():
        raise SystemExit(f"lean-toolchain mismatch for {lib['id']}")
    for rel, expected in lib["ported_sha256"].items():
        got = sha256_file(target_dir / rel)
        if got != expected:
            raise SystemExit(f"Ported hash mismatch for {lib['id']}/{rel}: {got} != {expected}")
    stamp_path = target_dir / ".materialize-stamp.json"
    if not stamp_path.is_file():
        raise SystemExit(f"Missing stamp file {stamp_path}")
    if json.loads(stamp_path.read_text(encoding="utf-8")) != expected_stamp(lib, True):
        raise SystemExit(f"Stamp mismatch for {lib['id']} at {stamp_path}")


def load_tarball_bytes(lib: dict, mirror_dir: Path | None) -> bytes:
    if mirror_dir is not None:
        for cand in (
            mirror_dir / f"{lib['id']}-{lib['commit']}.tar.gz",
            mirror_dir / f"{lib['dir_name']}-{lib['commit']}.tar.gz",
        ):
            if cand.is_file():
                return cand.read_bytes()
    url = lib["tarball_url"]
    with urllib.request.urlopen(url, timeout=60) as resp:
        data = resp.read()
    if mirror_dir is not None and os.access(mirror_dir, os.W_OK):
        cache_file = mirror_dir / f"{lib['id']}-{lib['commit']}.tar.gz"
        if not cache_file.exists():
            tmp = mirror_dir / f".{cache_file.name}.tmp.{os.getpid()}"
            tmp.write_bytes(data)
            tmp.replace(cache_file)
    return data


def materialize_tarball_subset(
    deps_dir: Path,
    lib: dict,
    mirror_dir: Path | None,
    force: bool,
) -> None:
    target_dir = deps_dir / lib["dir_name"]
    stamp_path = target_dir / ".materialize-stamp.json"
    want = expected_stamp(lib, True)

    if not force and stamp_path.is_file():
        try:
            if json.loads(stamp_path.read_text(encoding="utf-8")) == want:
                check_tarball_subset(target_dir, lib)
                print(f"[ok] {lib['id']} already materialized at {lib['commit'][:12]}")
                return
        except Exception:
            pass

    raw_tar = load_tarball_bytes(lib, mirror_dir)
    members: dict[str, bytes] = {}
    with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:gz") as tar:
        for m in tar:
            if not m.isfile():
                continue
            rel = m.name.partition("/")[2]
            if rel in ("LICENSE", "NOTICE", "lean-toolchain") or rel in lib["pristine_sha256"]:
                extracted = tar.extractfile(m)
                if extracted is not None:
                    members[rel] = extracted.read()

    if "LICENSE" not in members:
        raise SystemExit(f"Upstream tarball for {lib['id']} missing LICENSE")
    if sha256_bytes(members["LICENSE"]) != lib["license_sha256"]:
        raise SystemExit(f"Upstream LICENSE SHA-256 mismatch for {lib['id']}")
    if "lean-toolchain" not in members:
        raise SystemExit(f"Upstream tarball for {lib['id']} missing lean-toolchain")
    if sha256_bytes(members["lean-toolchain"]) != lib["upstream_lean_toolchain_sha256"]:
        raise SystemExit(f"Upstream lean-toolchain SHA-256 mismatch for {lib['id']}")

    for rel, expected in lib["pristine_sha256"].items():
        if rel not in members:
            raise SystemExit(f"Upstream tarball for {lib['id']} missing module {rel}")
        got = sha256_bytes(members[rel])
        if got != expected:
            raise SystemExit(f"Pristine SHA-256 mismatch for {lib['id']}/{rel}: {got} != {expected}")

    # Preserve .lake if present and not forcing clean wipe of build outputs.
    saved_lake = None
    if target_dir.exists():
        lake_dir = target_dir / ".lake"
        if not force and lake_dir.exists():
            saved_lake = deps_dir / f".saved-lake-{lib['dir_name']}.{os.getpid()}"
            shutil.move(str(lake_dir), str(saved_lake))
        shutil.rmtree(target_dir)

    target_dir.mkdir(parents=True, exist_ok=True)
    if saved_lake is not None:
        shutil.move(str(saved_lake), str(target_dir / ".lake"))

    for rel in lib["pristine_sha256"]:
        dst = target_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(members[rel])

    (target_dir / "LICENSE").write_bytes(members["LICENSE"])
    if "NOTICE" in members:
        (target_dir / "NOTICE").write_bytes(members["NOTICE"])
    (target_dir / "UPSTREAM_TOOLCHAIN").write_bytes(members["lean-toolchain"])
    (target_dir / "lean-toolchain").write_text(LEAN_TOOLCHAIN_TEXT, encoding="utf-8")

    lf_meta = lib["lakefile"]
    lf_src = TOOLCHAIN_DIR / lf_meta["path"]
    if sha256_file(lf_src) != lf_meta["sha256"]:
        raise SystemExit(f"Central lakefile hash mismatch for {lf_meta['path']}")
    shutil.copyfile(lf_src, target_dir / "lakefile.toml")

    for pm in lib.get("optional_patches", []):
        apply_patch(target_dir, verify_patch_hash(pm), strip=1)

    for rel, expected in lib["ported_sha256"].items():
        got = sha256_file(target_dir / rel)
        if got != expected:
            raise SystemExit(f"Ported SHA-256 mismatch for {lib['id']}/{rel}: {got} != {expected}")

    verify_license(target_dir, lib)
    stamp_path.write_text(json.dumps(want, indent=2) + "\n", encoding="utf-8")
    print(f"[materialized] {lib['id']} ({len(lib['selected_trial_modules'])} modules) at {lib['commit'][:12]}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--deps-dir",
        type=Path,
        default=TOOLCHAIN_DIR.parent / "checks" / "smoke" / "deps",
        help="Destination deps directory",
    )
    parser.add_argument(
        "--libs",
        default="all",
        help="Comma-separated library ids or 'all' (default: all)",
    )
    parser.add_argument(
        "--mirror-dir",
        type=Path,
        default=Path(os.environ["LEAN_SOURCE_MIRROR_DIR"]) if os.environ.get("LEAN_SOURCE_MIRROR_DIR") else None,
        help="Optional local mirror directory for git repos and pinned tarballs",
    )
    parser.add_argument(
        "--statlean-base-only",
        action="store_true",
        help="Materialize StatLean without the 4 optional module patches",
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Verify an existing deps directory without modifying files",
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Re-materialize libraries even when stamps match",
    )
    args = parser.parse_args()

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    all_libs = {lib["id"]: lib for lib in manifest["libraries"]}
    req = [x.strip() for x in args.libs.split(",") if x.strip()]
    if not req or req == ["all"]:
        selected = manifest["libraries"]
    else:
        unknown = [x for x in req if x not in all_libs]
        if unknown:
            raise SystemExit(f"Unknown library id(s): {', '.join(unknown)}")
        selected = [all_libs[x] for x in req]

    if not args.check_only:
        args.deps_dir.mkdir(parents=True, exist_ok=True)

    for lib in selected:
        if lib["materialization"] == "git_full":
            include_opt = not args.statlean_base_only if lib["id"] == "statlean" else True
            if args.check_only:
                check_git_full(args.deps_dir / lib["dir_name"], lib, include_opt)
                print(f"[verified] {lib['id']} (optional={include_opt})")
            else:
                materialize_git_full(args.deps_dir, lib, include_opt, args.mirror_dir, args.force)
        elif lib["materialization"] == "tarball_subset":
            if args.check_only:
                check_tarball_subset(args.deps_dir / lib["dir_name"], lib)
                print(f"[verified] {lib['id']} ({len(lib['selected_trial_modules'])} modules)")
            else:
                materialize_tarball_subset(args.deps_dir, lib, args.mirror_dir, args.force)
        else:
            raise SystemExit(f"Unsupported materialization mode: {lib['materialization']}")


if __name__ == "__main__":
    main()
