"""Check the first edition, then build and package the reader from the checked commit."""

import argparse
import collections
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

import replay_inputs


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
LEAN = ROOT / "lean"
TAG = "v1.0.0"
SLUG = "covariance-loss"
SOURCE = PAPER / TAG / f"{SLUG}-lean-{TAG}.zip"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def verifier(lean):
    spec = importlib.util.spec_from_file_location("kernel_checks", lean / "tools/kernel_checks.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def inventory(folder, exclude=()):
    paths = {}
    for directory, dirs, files in os.walk(folder):
        here = Path(directory)
        dirs[:] = [d for d in dirs if (here / d).relative_to(folder).as_posix() not in exclude]
        for name in dirs + files:
            path = here / name
            require(not path.is_symlink(), f"Unexpected link {path}")
        for name in files:
            path = here / name
            relative = path.relative_to(folder).as_posix()
            if relative not in exclude:
                require(path.is_file() and not any(c in relative for c in "\n\r\\"), f"Bad path {relative}")
                paths[relative] = sha(path.read_bytes())
    return paths


def sums(paths):
    return "".join(f"{paths[name]}  {name}\n" for name in sorted(paths)).encode()


def members(archive):
    names = archive.namelist()
    require(names and len(names) == len(set(names)), "Missing or duplicate ZIP members")
    for info in archive.infolist():
        path = Path(info.filename)
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename
                and path.as_posix() == info.filename and info.external_attr >> 28 in (0, 8),
                f"Invalid ZIP entry {info.filename}")
    return {n: sha(archive.read(n)) for n in names}


def check_sources(source, lean, record):
    spec = record["lean"]["source_archive"]
    require(spec["filename"] == source.name and spec["sha256"] == sha(source.read_bytes())
            and spec["bytes"] == source.stat().st_size, "Lean download differs from the verification record")
    with zipfile.ZipFile(source) as archive:
        packed = members(archive)
    tree = inventory(lean, {".pixi", ".lake", ".toolchain", "deps", "rebuilt"})
    require(packed == tree and len(packed) == spec["file_count"], "Lean ZIP and build inputs differ")
    require(tree.pop("SHA256SUMS") == sha(sums(tree)) == record["checks"]["evidence_sha256"]["archive_sums"],
            "Wrong Lean checksums")
    manifest = load(lean / "manifest.json")
    require(set(manifest["approved_axioms"]) == AXIOMS == set(record["lean"]["approved_axioms"]),
            "Unexpected axiom policy")
    require((lean / "lean-toolchain").read_text().strip() == record["lean"]["toolchain"], "Wrong Lean toolchain")
    libraries = manifest["libraries"]
    require(len({lib["id"] for lib in libraries}) == len(libraries) == 6, "Incomplete library inventory")
    for lib in libraries:
        require(tree.get(lib["license_file"]) == lib["license_sha256"], f"Wrong license for {lib['id']}")
    lock = load(lean / "lake-manifest.json")
    mathlib = [pkg for pkg in lock["packages"] if pkg["name"] == "mathlib"]
    require(len(mathlib) == 1 and re.fullmatch("[0-9a-f]{40}", mathlib[0]["rev"]), "Missing mathlib revision")
    report = (source.parent.parent / "verification/multi-kernel.json").read_bytes()
    files = {name: (lean / name).read_bytes() for name in packed}
    verifier(lean).check_download(record, manifest, report, files)
    replay_inputs.verify(files, record["checks"]["replay"]["prior"], manifest["replay_scope"])
    return manifest


def check():
    entries = inventory(ROOT, {".git", "SHA256SUMS", "dist", "lean/.pixi", "lean/.lake", "lean/.toolchain",
                               "lean/deps", "lean/rebuilt"})
    require(sums(entries) == (ROOT / "SHA256SUMS").read_bytes(), "Changed release inputs")
    record = load(PAPER / "verification/verification-record.json")
    require(record["paper"]["id"] == SLUG and record["paper"]["release_tag"] == TAG, "Wrong edition")
    require(set(record["paper"]["editions"]) == {"reading", "article", "supplement"}, "Missing edition")
    for name, edition in record["paper"]["editions"].items():
        require(entries[f"paper/{name}.pdf"] == edition["pdf_sha256"], f"Wrong {name} PDF")
    require(set(record["reports"]) == {"build_record", "axiom_audit"}, "Incomplete verification reports")
    for report in record["reports"].values():
        require(entries["paper/verification/" + report["filename"]] == report["sha256"], "Wrong report")
    for name in ("preprint-tex.zip", "main-supplement-tex.zip", "numerical-supplement.zip", "citations.bib",
                 "LICENSE-PAPER.txt", "LICENSES.md", "THIRD_PARTY_NOTICES.md"):
        require(f"paper/{name}" in entries, f"Missing {name}")
    manifest = check_sources(SOURCE, LEAN, record)
    reader = PAPER / TAG / "reader"
    mapping = load(reader / "correspondence.json")
    verifier(LEAN).check_correspondence(record, manifest, mapping)
    require(mapping["paper"]["id"] == SLUG and all(
        mapping["paper"]["editions"][edition]["pdf_sha256"] == data["pdf_sha256"]
        for edition, data in record["paper"]["editions"].items()), "Reader edition mismatch")
    offline = record["lean"]["offline_reader_archive"]
    require(offline["filename"] == "offline-lean-reader.zip" and
            offline["sha256"] == entries[f"paper/{TAG}/offline-lean-reader.zip"], "Wrong offline reader")
    with zipfile.ZipFile(PAPER / TAG / offline["filename"]) as bundle:
        name = "verification/multi-kernel.json"
        require(bundle.namelist().count(name) == 1 and sha(bundle.read(name)) == entries["paper/" + name],
                "Offline reader has a different multi-kernel report")
    return entries, record


def root_commit(entries):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT)

    head = git("rev-parse", "HEAD").decode().strip()
    header, message = git("cat-file", "commit", head).split(b"\n\n", 1)
    require(b"\nparent " not in header and not re.search(rb"(?im)^co-authored-by:", message), "Expected one root commit")
    require(git("show", "-s", "--format=%an <%ae>", head) == git("show", "-s", "--format=%cn <%ce>", head),
            "The author and committer must match")
    tracked = set(git("ls-tree", "-r", "--name-only", "-z", head).decode().rstrip("\0").split("\0"))
    require(tracked == set(entries) | {"SHA256SUMS"} and not git("diff", "--name-only", head, "--"),
            "The checked inputs differ from the commit")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ["GITHUB_SHA"] == head and os.environ["GITHUB_REF"] == "refs/heads/main"
                and os.environ["GITHUB_REPOSITORY"] == "ajsuarez-research/covariance-loss",
                "The workflow is running on the wrong commit, branch or repository")
    return head


def run_step(task):
    if task == "kernels" and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted":
        subprocess.run(["bash", str(ROOT / "scripts/replay-space.sh")], check=True)
    tail = collections.deque(maxlen=25)
    digest = hashlib.sha256()
    with subprocess.Popen(["pixi", "run", "--locked", task], cwd=LEAN, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as process:
        for line in process.stdout:
            digest.update(line)
            tail.append(line.decode(errors="replace").strip()[:480])
        if process.wait():
            report = LEAN / "rebuilt/kernels.json"
            if task == "kernels" and report.is_file():
                for step, data in load(report).get("report", {}).items():
                    if isinstance(data, dict) and data.get("judgement") == "success":
                        continue
                    message = json.dumps(data, ensure_ascii=True)
                    if len(message) > 3000:
                        message = message[:1500] + " ... " + message[-1500:]
                    print(f"Replay {step}: {message}", flush=True)
            raise SystemExit(f"{task} failed\n" + "\n".join(tail))
    print(f"{task} passed", flush=True)
    return {"task": task, "sha256": digest.hexdigest(), "exit": 0}


def answers():
    output = (LEAN / "rebuilt/axioms.txt").read_text()
    pattern = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.M)
    require(not pattern.sub("", output).strip(), "Unrecognized axiom output")
    rows = [[name.replace("«", "").replace("»", ""), sorted(x.strip() for x in used.split(",") if x.strip())]
            for name, used in pattern.findall(output)]
    return sha((json.dumps(rows, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode())


def build():
    entries, record = check()
    head = root_commit(entries)
    require(not (LEAN / ".lake/build").exists(), "Use a clean source checkout")
    tasks = ("verify-files", "toolchain", "materialize", "check-deps", "cache", "build", "audit", "kernels")
    steps = [run_step(step) for step in tasks]
    require(answers() == record["checks"]["evidence_sha256"]["rerun_answers"], "Axiom answers differ")
    standard = verifier(LEAN).summarize("kernels", (LEAN / "rebuilt/kernels.json").read_bytes(), steps[-1]["exit"])
    require(check()[0] == entries and root_commit(entries) == head, "Inputs changed during the run")
    receipt = {"commit": head, "version": TAG, "source_sha256": sha(SOURCE.read_bytes()),
               "standard": standard, "prior": record["checks"]["replay"]["prior"],
               "inputs_sha256": sha(sums(entries)), "axiom_answers_sha256": answers(), "steps": steps}
    if os.environ.get("GITHUB_ACTIONS") == "true":
        receipt.update(repository=os.environ["GITHUB_REPOSITORY"], run_id=int(os.environ["GITHUB_RUN_ID"]),
                       attempt=int(os.environ["GITHUB_RUN_ATTEMPT"]))
    out = ROOT / "dist"
    out.mkdir(exist_ok=False)
    evidence = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
    (out / "build-evidence.json").write_bytes(evidence)
    site = inventory(PAPER, {"SHA256SUMS"})
    with zipfile.ZipFile(out / f"{SLUG}-{TAG}.zip", "x", compression=zipfile.ZIP_DEFLATED) as archive:
        for name in sorted(site):
            archive.write(PAPER / name, name)
        path = "verification/build-evidence.json"
        require(path not in site, "Build evidence must be generated from this commit")
        archive.writestr(path, evidence)
        site[path] = sha(evidence)
        archive.writestr("SHA256SUMS", sums(site))
    (out / "SHA256SUMS").write_bytes(sums(inventory(out)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=("check", "root", "build"))
    command = parser.parse_args().task
    if command == "build":
        build()
    else:
        inputs, _ = check()
        if command == "root":
            root_commit(inputs)
        print(f"Checked {len(inputs)} files, including the Lean project and its downloadable archive.")
