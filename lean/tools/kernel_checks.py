from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path


TOOLCHAIN = "leanprover/lean4:v4.37.1"
CHECKERS = ("Lean default", "Lean paranoid", "con-leche", "con-ron", "lean4lean", "nanoda")
TASKS = {"kernels": CHECKERS[:1], "kernels-paranoid": CHECKERS}
STEPS = ("resolve_dependencies", "build_report", "check_axioms")
CURRENT = "lean-multi-kernel/v2"
STAGED_HELPER = "99fdfd78b37eb18d2ba80314d3c0400895f8fc4ab66eefdf1857d4ce9e0e1b9d"
NANODA = "5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe"
NANODA_CONFIG = {"export_file_path": "/input.ndjson", "nat_extension": True, "num_threads": 1,
                 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "string_extension": True,
                 "unpermitted_axiom_hard_error": False, "use_stdin": False, "print_success_message": True,
                 "print_axioms": False}


def require(ok, reason):
    if not ok:
        raise ValueError("Lean replay: " + reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def success(task, entry):
    require(task in TASKS and isinstance(entry, dict), f"missing or unknown task {task}")
    require(set(entry) == {"command", "exit", "report_sha256", "version", "sandboxed", "judgement",
                           "steps", "judgements"}, f"unexpected fields in {task} summary")
    require(entry.get("command") == f"pixi run --locked {task}", f"{task} command changed")
    require(type(entry.get("exit")) is int and entry["exit"] == 0, f"{task} exit was {entry.get('exit')}")
    require(entry.get("sandboxed") is True, f"{task} was not sandboxed")
    require(entry.get("version") == "0.1.0", f"{task} report version differs")
    require(entry.get("judgement") == "accepted", f"{task} was not accepted")
    require(sha(entry.get("report_sha256")), f"missing {task} report digest")
    for key, expected in (("steps", STEPS), ("judgements", TASKS[task])):
        found = entry.get(key)
        require(isinstance(found, dict), f"{task} has no {key}")
        for name in expected:
            require(found.get(name) == "success", f"{task} {name} returned {found.get(name, 'no result')}")
        require(set(found) == set(expected), f"{task} has unexpected {key}")


def summarize(task, raw, code):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), f"{task} report has duplicate keys")
        return result

    data = json.loads(raw, object_pairs_hook=unique)
    require(isinstance(data, dict) and isinstance(data.get("report"), dict), f"no {task} report")
    report = data["report"]
    programs = report.get("kernel_reports")
    require(isinstance(programs, dict), f"no {task} kernel reports")

    def verdict(row):
        return row.get("judgement") if isinstance(row, dict) else None

    result = {"command": f"pixi run --locked {task}", "exit": code, "report_sha256": digest(raw),
              "version": data.get("version"), "sandboxed": data.get("sandboxed"), "judgement": data.get("judgement"),
              "steps": {name: verdict(report.get(name)) for name in STEPS},
              "judgements": {name: verdict(row) for name, row in programs.items()}}
    success(task, result)
    return result


def collect(folder: Path, exits):
    runs = {}
    for task in TASKS:
        path = folder / f"{task}.json"
        require(path.is_file(), f"missing {task} report")
        runs[task] = summarize(task, path.read_bytes(), exits.get(task))
    verify(runs)
    return runs


def verify(runs):
    require(isinstance(runs, dict) and set(runs) == set(TASKS), "need both default and paranoid runs")
    for task in TASKS:
        success(task, runs[task])
    require(len({run["report_sha256"] for run in runs.values()}) == len(TASKS), "duplicate replay report")


def encoded(data):
    return (json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2) + "\n").encode()


def local_imports(data):
    text = data.decode()
    at = 0
    while at < len(text):
        if match := re.compile(r"\s+|--[^\n]*|(?:module|prelude)\b").match(text, at):
            at = match.end()
        elif text.startswith("/-", at):
            depth = 1
            at += 2
            for token in re.compile(r"/-|-/").finditer(text, at):
                depth += 1 if token[0] == "/-" else -1
                if not depth:
                    at = token.end()
                    break
            require(not depth, "unterminated import header comment")
        elif match := re.compile(r"(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.']+)").match(text, at):
            yield match[1]
            at = match.end()
        else:
            break


def module_scope(files, project):
    modules = {p[:-5].replace("/", "."): data for p, data in files.items()
               if p.endswith(".lean") and p not in ("AxiomAudit.lean", "Evidence.lean") and not p.startswith("deps/")}
    reached, queue = set(), [project]
    while queue:
        name = queue.pop()
        if name not in reached and name in modules:
            reached.add(name)
            queue.extend(local_imports(modules[name]))
    own = {m for m in reached if m == project or m.startswith(project + ".")}
    require(own, "missing root module")
    return dict(targets=[project], project_modules=len(own), local_modules=len(reached),
                modules_sha256=digest(encoded(sorted(reached)))), reached


def proof_inputs(files, scope, *, native=False):
    fixed = {"lake-manifest.json", "lakefile.toml", "lean-toolchain", "pixi.lock", "tools/replay.lock",
             "tools/with-lean.sh", "tools/materialize.py", "AxiomAudit.lean"}
    if native:
        fixed -= {"tools/replay.lock", "tools/materialize.py"}
        fixed.add("tools/check-deps.sh")
    require(fixed <= files.keys(), "incomplete proof inputs")
    require(files["lean-toolchain"].decode().strip() == TOOLCHAIN, "different Lean toolchain")
    lake = tomllib.loads(files["lakefile.toml"].decode())
    targets = lake.get("defaultTargets")
    require(isinstance(targets, list) and len(targets) == 1 and targets == scope["targets"],
            "wrong default targets")
    actual, _ = module_scope(files, targets[0])
    require(all(scope.get(key) == value for key, value in actual.items()), "invalid module scope")
    hashes = {name: digest(data) for name, data in files.items()
              if name in fixed or name.endswith(".lean") or name.startswith(("patches/", "lakefiles/", "deps/"))}
    if not native:
        libraries = json.loads(files["manifest.json"])["libraries"]
        require(all(re.fullmatch("[0-9a-f]{40}", lib.get("commit", "")) for lib in libraries), "unpinned library")
        hashes["manifest.json#libraries"] = digest(encoded([
            {k: v for k, v in lib.items() if not k.startswith("license")} for lib in libraries]))
    return {"files": hashes, "toolchain": TOOLCHAIN, "checkers": list(CHECKERS),
            "scope": actual}


def current_inputs(original):
    require(original.get("checkers") == list(CHECKERS), "missing original proof input manifest")
    return original | {"checkers": ["Lean default", "nanoda"]}


def nanoda_attempt(row, standard, inputs_sha256):
    fields = {"command", "version", "binary_sha256", "sandboxed", "inputs_sha256", "standard_sha256",
              "export", "report_sha256", "exit", "elapsed_ms", "status", "reason", "diagnostic",
              "checked", "skipped_axioms", "config_sha256", "timeout_seconds", "memory_mib"}
    require(isinstance(row, dict) and set(row) == fields,
            "missing or unexpected Nanoda evidence")
    unavailable = row["status"] == "inconclusive" and row["reason"] == "unavailable"
    missing = unavailable and row["diagnostic"] == "checker-unavailable" and row["binary_sha256"] is None
    require(row["sandboxed"] is True and row["inputs_sha256"] == inputs_sha256
            and row["standard_sha256"] == standard["report_sha256"]
            and ((missing and row["version"] is None) or (row["version"] == "0.4.31" and row["binary_sha256"] == NANODA))
            and sha(row["report_sha256"])
            and row["report_sha256"] != row["standard_sha256"], "unbound Nanoda run")
    export = row["export"]
    require(isinstance(export, dict) and set(export) == {"bytes", "declarations", "sha256", "after_sha256"}
            and sha(export["sha256"]) and export["sha256"] == export["after_sha256"]
            and all(type(export[key]) is int and export[key] > 0 for key in ("bytes", "declarations"))
            and export["bytes"] > export["declarations"], "missing or changed proof export")
    require(type(row["elapsed_ms"]) is int and row["elapsed_ms"] >= 0 and type(row["exit"]) is int
            and row["skipped_axioms"] in ([], ["sorryAx"]), "invalid Nanoda result or unexpected skipped axiom")
    require(all(type(row[key]) is int and row[key] > 0 for key in ("timeout_seconds", "memory_mib")),
            "missing Nanoda resource limits")
    require(row["command"] == "/nanoda /config.json" and row["config_sha256"] == digest(encoded(NANODA_CONFIG)),
            "wrong Nanoda command or settings")
    if row["status"] == "passed":
        require(row["reason"] == "accepted" and row["exit"] == 0
                and row["diagnostic"] == ("skipped-sorryAx-declaration" if row["skipped_axioms"] else "success")
                and type(row["checked"]) is int and row["checked"] > 0
                and row["checked"] + len(row["skipped_axioms"]) == export["declarations"],
                "Nanoda did not check the complete export")
        output = f"Checked {row['checked']} declarations with no errors"
        if row["skipped_axioms"]:
            output += ', skipping exported but unpermitted axioms ["sorryAx"]'
        require(row["report_sha256"] == digest((output + "\n").encode()), "wrong Nanoda acceptance digest")
    else:
        require(row["status"] == "inconclusive" and row["checked"] is None
                and (row["reason"], row["diagnostic"], row["exit"]) in {
                    ("timeout", "time-limit", 124), ("resource", "allocation-failed", -6),
                    ("resource", "allocation-failed", 134), ("unavailable", "cannot-execute", 126),
                    ("unavailable", "checker-unavailable", 127), ("unavailable", "cannot-execute", 1),
                    ("unavailable", "checker-unavailable", 1)},
                "unexplained Nanoda result requires investigation")
        require(row["reason"] != "timeout" or row["elapsed_ms"] >= row["timeout_seconds"] * 1000,
                "timeout reported before the time limit")
        if unavailable:
            cause = "No such file or directory" if row["diagnostic"] == "checker-unavailable" else "Permission denied"
            require(row["report_sha256"] == digest(f"bwrap: execvp /nanoda: {cause}\n".encode()),
                    "unconfirmed checker launch failure")


def attempt_report(original, manifests, standard, attempt):
    proof = current_inputs(original)
    report = dict(schema=CURRENT, platform="linux-x86_64", original_inputs_sha256=digest(encoded(original)),
                  inputs=proof, kernels={"kernels": standard, "nanoda": attempt})
    raw = encoded(report)
    binding = dict(filename="multi-kernel.json", sha256=digest(raw), inputs_sha256=digest(encoded(proof)),
                   manifests=manifests)
    prior_report(raw, binding, original)
    return report, binding


def prior_report(raw, binding, inputs=None):
    require(isinstance(binding, dict) and binding.get("filename") == "multi-kernel.json"
            and digest(raw) == binding.get("sha256"), "missing or corrupt multi-kernel report")
    report = json.loads(raw)
    current = report.get("schema") == CURRENT
    require(set(report) == {"schema", "platform", "inputs", "kernels"} |
            ({"original_inputs_sha256"} if current else set()), "unexpected report fields")
    require((current or report.get("schema") == "lean-multi-kernel/v1") and report.get("platform") == "linux-x86_64"
            and raw == encoded(report), "wrong multi-kernel report")
    proof = report["inputs"]
    require(proof["toolchain"] == TOOLCHAIN
            and digest(encoded(proof)) == binding.get("inputs_sha256"), "wrong proof inputs or checkers")
    original = proof | {"checkers": list(CHECKERS)}
    if inputs is not None:
        require(inputs == original, "distributed proof inputs differ from the prior run")
    runs = report["kernels"]
    if current:
        require(proof == current_inputs(original) and report["original_inputs_sha256"] == digest(encoded(original))
                and isinstance(runs, dict) and set(runs) == {"kernels", "nanoda"}, "wrong native input binding")
        success("kernels", runs["kernels"])
        nanoda_attempt(runs["nanoda"], runs["kernels"], binding["inputs_sha256"])
    else:
        require(proof == original, "wrong historical checkers")
        verify(runs)
    return runs


def verified_source(receipt, *, toolchain, source_sha256, proof_sha256, scope):
    require(isinstance(receipt, dict) and receipt.get("toolchain") == toolchain == TOOLCHAIN, "wrong toolchain")
    archive = receipt.get("archive")
    require(isinstance(archive, dict) and sha(source_sha256) and sha(proof_sha256)
            and archive.get("sha256") == source_sha256 and archive.get("proof_files_sha256") == proof_sha256,
            "archive or proof source changed")
    run = receipt.get("rerun")
    require(isinstance(run, dict) and run.get("platform") == "linux-x86_64", "no Linux run")
    require(isinstance(scope, dict) and scope.get("targets") and scope.get("project_modules", 0) > 0
            and scope.get("local_modules", 0) >= scope["project_modules"] and scope.get("mapped_declarations", 0) > 0
            and sha(scope.get("modules_sha256")) and scope == run.get("scope"), "wrong replay scope")
    exits = run.get("exit_codes")
    require(isinstance(exits, dict), "missing step exits")
    require(set(exits) == {"verify-files", "toolchain", "materialize", "check-deps", "build", "audit", "kernels"},
            "expected one routine standard replay")
    for key in exits:
        require(type(exits.get(key)) is int and exits[key] == 0, f"missing or failed {key}")
    require(type(run.get("build_jobs")) is int and run["build_jobs"] > 0, "missing clean build")
    success("kernels", run.get("standard"))
    return run["standard"]


def check_packaging(packaging, files, released_sums):
    hashes = {name: digest(data) for name, data in files.items() if name != "SHA256SUMS"}

    def sums(tree):
        return "".join(f"{tree[name]}  {name}\n" for name in sorted(tree)).encode()

    require(files.get("SHA256SUMS") == sums(hashes) and digest(files["SHA256SUMS"]) == released_sums,
            "wrong distributed archive checksums")
    require(isinstance(packaging, dict) and set(packaging) == {"archive_sha256", "archive_sums", "changed"}
            and sha(packaging["archive_sha256"]), "missing staged archive identity")
    changed = packaging["changed"]
    require(isinstance(changed, dict) and changed.keys() <= {"README.md", "tools/kernel_checks.py"}
            and all(name in hashes and sha(before) and before != hashes[name] for name, before in changed.items())
            and digest(sums(hashes | changed)) == packaging["archive_sums"],
            "unreviewed file differs from the staged archive")
    helper = "tools/kernel_checks.py"
    if helper in changed:
        require(changed[helper] == STAGED_HELPER and files[helper] == Path(__file__).read_bytes(),
                "unreviewed distributed replay helper")


def check_download(record, manifest, raw, files):
    checks, lean = record["checks"], record["lean"]
    archive = lean["source_archive"]
    replay = checks.get("replay")
    require(isinstance(replay, dict) and replay.get("schema") == "lean-replay/v1", "missing release replay")
    require(replay.get("toolchain") == lean["toolchain"] == TOOLCHAIN, "different Lean version")
    for field, key in (("source_sha256", "sha256"), ("proof_files_sha256", "proof_files_sha256")):
        require(sha(replay.get(field)) and replay[field] == archive.get(key), "different source archive")
    scope = manifest.get("replay_scope")
    require(isinstance(scope, dict) and replay.get("scope") == scope and sha(scope.get("modules_sha256"))
            and scope.get("targets") == [manifest["project"]]
            and scope.get("mapped_declarations") == len(manifest["mapped_axioms"]) > 0
            and scope.get("local_modules", 0) >= scope.get("project_modules", 0) > 0, "different replay scope")
    evidence = checks["evidence_sha256"]
    require(sha(evidence.get("source_check")) and replay.get("source_check_sha256") == evidence["source_check"]
            and sha(evidence.get("rerun_answers")) and replay.get("audit", {}).get("answers_sha256")
            == evidence["rerun_answers"], "different source or audit result")
    for key in ("lean_build", "axiom_audit"):
        step = checks.get(key) or {}
        require(step.get("status") == "passed" and step.get("archive_sha256") == archive["sha256"],
                f"missing or mismatched {key}")
    success("kernels", replay.get("standard"))
    prior = replay.get("prior")
    runs = prior_report(raw, prior, proof_inputs(files, scope))
    require(prior["kernels"] == runs, "displayed verdicts differ from the prior report")
    if "nanoda" in runs:
        require(runs["kernels"] == replay["standard"], "standard differs from the recorded attempt")
        approved = set(NANODA_CONFIG["permitted_axioms"])
        require(set(replay["audit"]["observed_axioms"]) <= approved
                and all(set(axioms) <= approved for axioms in manifest["mapped_axioms"].values()),
                "unapproved axiom in the released proofs")
        check_packaging(replay.get("packaging"), files, evidence.get("archive_sums"))


def check_correspondence(record, manifest, mapping):
    check_pairings(mapping, record["checks"]["replay"]["correspondence_sha256"])
    require({k: sorted(v["axioms"]) for k, v in mapping["declarations"].items()} == manifest["mapped_axioms"],
            "reader and Lean axiom inventories differ")


def check_pairings(mapping, expected):
    summary = mapping["mapping"]["claims"]
    require(summary["schema"] == "lean-claims/v1" and summary["state"] == "reviewed"
            and summary["claims"] > 0 and expected == digest(encoded(mapping)), "missing or changed correspondence")
    total = 0
    for item in mapping["items"]:
        if item["status"] not in ("verified", "partial", "definition", "assumption"):
            continue
        coverage = item.get("coverage") or {}
        require(item.get("claims") and coverage.get("verdict") == "accepted" and sha(coverage.get("digest")),
                "missing statement coverage")
        for claim in item["claims"]:
            total += 1
            review = claim.get("review") or {}
            require(review.get("verdict") == "accepted" and sha(review.get("digest")), "missing claim comparison")
            if claim["kind"] in ("result", "definition"):
                principal = claim.get("principal") or []
                require(0 < len(principal) <= 6 and all(
                    p["name"] in mapping["declarations"] and p.get("clauses") for p in principal),
                    "missing principal comparison")
    require(total == summary["claims"], "incomplete reviewed claim inventory")


def native_report(files, mapping, results, binding, raw):
    project, = tomllib.loads(files["lakefile.toml"].decode())["defaultTargets"]
    scope, reached = module_scope(files, project)
    require(scope["project_modules"] == mapping["lean"]["modules"] and
            all(row["module"] in reached or row["module"].startswith("Mathlib.")
                for row in mapping["declarations"].values()), "incomplete project coverage")
    runs = prior_report(raw, binding, proof_inputs(files, scope, native=True))
    require(results["schema"] == "lean-release-results/v1" and
            any(run["platform"] == "linux-x86_64" for run in results["runs"]), "no clean Linux run")
    if "nanoda" in runs:
        linux_runs = [run for run in results["runs"] if run["platform"] == "linux-x86_64"]
        require(len(linux_runs) == 1 and linux_runs[0].get("original_inputs_sha256")
                == json.loads(raw)["original_inputs_sha256"], "different original vendored proof input digest")
    for run in results["runs"]:
        linux = run["platform"] == "linux-x86_64"
        require(run.get("passed") is True and (linux or run["platform"] == "macos-arm64"), "failed rehearsal")
        expected = ["check", "cache", "build", "audit", "evidence", "verify", "check-deps"] + (["kernels"] if linux else [])
        require([s["name"] for s in run["steps"]] == expected and
                all(type(s["exit"]) is int and s["exit"] == 0 for s in run["steps"]), "incomplete rehearsal")
        require(len(run.get("kernels", [])) == int(linux), "wrong replay count")
        for row in run.get("kernels", []):
            success("kernels", row["summary"])
            if "nanoda" in runs:
                require(row["summary"] == runs["kernels"], "changed native standard report")
            require(row["exit"] == 0 and row["command"] == row["summary"]["command"]
                    and row["sandboxed"] is True and row["axioms"] == "success"
                    and row["judgements"] == row["summary"]["judgements"] and row["programs"] == ["Lean default"]
                    and row["result"] == "all accepted", "wrong standard replay receipt")


def evidence(release, config, mapping):
    version = config["release"]["version"].removeprefix("v")
    require(re.fullmatch(r"[0-9][A-Za-z0-9.-]*", version), "invalid version")
    path = release / f"lean-source-check-v{version}.json"
    require(path.is_file(), f"missing {path.name}")
    raw = path.read_bytes()
    require(digest(raw) == config["release"].get("source_check_sha256"), "unregistered source check")
    receipt = json.loads(raw)
    require(receipt.get("schema") == "lean-source-check/v1" and receipt.get("release_tag") == "v" + version
            and receipt.get("paper") == config["paper"]["id"], "wrong paper or version")
    binding = json.dumps([config["pins"], mapping], sort_keys=True, ensure_ascii=False).encode()
    require(receipt.get("edition_sha256") == digest(binding), "wrong edition or correspondence")
    scope = receipt["rerun"]["scope"]
    require(scope.get("targets") == [config["lean"]["roots"][0]]
            and scope.get("project_modules") == mapping["lean"]["modules"]
            and scope.get("mapped_declarations") == len(mapping["declarations"]), "different project or mapping")
    archive = receipt["archive"]
    standard = verified_source(receipt, toolchain=mapping["lean"]["toolchain"], source_sha256=archive["sha256"],
                           proof_sha256=archive["proof_files_sha256"], scope=scope)
    prior = receipt["rerun"].get("prior")
    require(isinstance(prior, dict) and prior == config["release"].get("multi_kernel"), "unregistered prior report")
    report = release / "multi-kernel.json"
    require(report.is_file(), "missing prior report")
    runs = prior_report(report.read_bytes(), prior)
    audit = receipt["rerun"].get("audit") or {}
    require(sha(audit.get("answers_sha256")) and audit.get("distinct", 0) >= len(mapping["declarations"]) > 0
            and audit.get("queries", 0) >= audit["distinct"]
            and set(audit["observed_axioms"]) <= set(mapping["lean"]["approved_axioms"]), "incomplete axiom audit")
    result = {"schema": "lean-replay/v1", "source_sha256": archive["sha256"], "toolchain": receipt["toolchain"],
            "scope": scope, "proof_files_sha256": archive["proof_files_sha256"], "standard": standard,
            "prior": prior | {"kernels": runs},
            "source_check_sha256": digest(raw), "audit": audit}
    if "nanoda" in runs:
        require(set(audit["observed_axioms"]) <= set(NANODA_CONFIG["permitted_axioms"]),
                "unapproved axiom in the native audit")
        result["packaging"] = receipt["rerun"]["packaging"]
    return result


def run(task):
    require(task in TASKS, "unknown task")
    root = Path.cwd()
    environment = root / "rebuilt/replay"
    environment.mkdir(parents=True, exist_ok=True)
    for suffix in ("toml", "lock"):
        (environment / f"pixi.{suffix}").write_bytes((root / f"tools/replay.{suffix}").read_bytes())
    command = ["pixi", "run", "--locked", "--manifest-path", str(environment / "pixi.toml"), "-e", "kernels",
               "bash", "-c", 'cd "$1" && shift && exec bash tools/with-lean.sh lake check "$@"', "check", str(root)]
    if task == "kernels-paranoid":
        command.append("--paranoid")
    path = Path("rebuilt") / f"{task}.json"
    path.parent.mkdir(exist_ok=True)
    with path.open("wb") as output:
        code = subprocess.run([*command, "--json"], stdout=output).returncode
    summary = summarize(task, path.read_bytes(), code)
    path.with_name(f"{task}-summary.json").write_bytes(encoded(summary))
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    if sys.argv[1:] == ["--standard", "rebuilt/kernels.json"]:
        path = Path(sys.argv[2])
        summary = summarize("kernels", path.read_bytes(), 0)
        path.with_name("kernels-summary.json").write_bytes(encoded(summary))
        print(json.dumps(summary, sort_keys=True))
    else:
        run(sys.argv[1])
