import json
import re
import subprocess
import sys
from pathlib import Path

if sys.argv[1:] == ["--files"]:
    paths = [line[66:] for line in Path("SHA256SUMS").read_text().splitlines()]
    present = set()
    for item in Path(".").iterdir():
        if item.name in {".pixi", ".toolchain", ".lake", ".git", "deps", "rebuilt"}:
            continue
        for path in (item, *item.rglob("*")):
            if path.is_symlink():
                raise SystemExit("Unexpected source link")
            if path.is_file():
                present.add(path.as_posix())
    if len(paths) != len(set(paths)) or present != set(paths) | {"SHA256SUMS"}:
        raise SystemExit("The source file list differs from SHA256SUMS")
    subprocess.run(["sha256sum", "--check", "--strict", "--quiet", "SHA256SUMS"], check=True)
    raise SystemExit(0)

data = json.loads(Path("manifest.json").read_bytes())
mapped = data["mapped_axioms"]
driver = Path("AxiomAudit.lean").read_text()
wanted = re.findall(r"^#print axioms (\S+)", driver, re.M)
extra = sorted(set(mapped) - set(wanted))
out = Path("rebuilt")
out.mkdir(exist_ok=True)
target = out / "Check.lean"
target.write_text(driver + "\n" + "".join(f"#print axioms {n}\n" for n in extra))
with (out / "axioms.txt").open("w") as stream:
    subprocess.run(["bash", "tools/with-lean.sh", "lake", "env", "lean", str(target)], stdout=stream, check=True)
text = (out / "axioms.txt").read_text()
pattern = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.M)
rows = pattern.findall(text)
if pattern.sub("", text).strip() or len(rows) != len(wanted) + len(extra):
    raise SystemExit("Unexpected output or missing axiom rows")
found = {}
for (name, used), expected in zip(rows, wanted + extra, strict=True):
    name = name.replace("«", "").replace("»", "")
    if name != expected and name != data["project"] + "." + expected:
        raise SystemExit(f"Unexpected declaration {name}, expected {expected}")
    found[name] = sorted(a.strip() for a in used.split(",") if a.strip())
    if set(found[name]) - set(data["approved_axioms"]):
        raise SystemExit(f"Unapproved axioms for {name}")
for name, axioms in mapped.items():
    if found.get(name) != sorted(axioms):
        raise SystemExit(f"Different axiom dependencies for {name}")
print(f"Checked {len(wanted)} audit directives and all {len(mapped)} mapped declarations.")
