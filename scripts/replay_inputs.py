import hashlib
import json


def manifests(files, *, native=False):
    names = ("pixi.toml",) if native else ("pixi.toml", "tools/replay.toml")
    if not all(files.get(name) for name in names):
        raise ValueError("missing Pixi replay manifest")
    return {name: hashlib.sha256(files[name]).hexdigest() for name in names}


def verify(files, prior, scope, *, native=False):
    expected = prior.get("manifests")
    if manifests(files, native=native) != expected:
        raise ValueError("Pixi activation differs from the reviewed replay environment")
    drivers = {"AxiomAudit.lean", "Evidence.lean"} if native else {"AxiomAudit.lean"}
    modules = sorted(name[:-5].replace("/", ".") for name in files
                     if name.endswith(".lean") and name not in drivers and not name.startswith("deps/"))
    inventory = (json.dumps(modules, ensure_ascii=False, indent=2) + "\n").encode()
    if len(modules) != scope["local_modules"] or hashlib.sha256(inventory).hexdigest() != scope["modules_sha256"]:
        raise ValueError("distributed modules differ from the replay closure")
