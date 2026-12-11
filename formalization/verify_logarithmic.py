#!/usr/bin/env python3
"""Build QRAC logarithmic modules in a clean temporary directory.
Run using the Mathlib project's lake env and pass --endpoint MODULE for release.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--endpoint", action="append", default=[],
               help="Require this root module; may be repeated.")
args = p.parse_args()
base = Path(__file__).resolve().parent / "logarithmic"
sources = {}
for path in sorted(base.rglob("*.lean")):
    if any(s.startswith(".") for s in path.relative_to(base).parts):
        continue
    if path.stem in sources:
        raise SystemExit(f"Ambiguous Lean module {path.stem}: {sources[path.stem]} and {path}")
    sources[path.stem] = path
targets = args.endpoint or list(sources)
deps = {}
for name, path in sources.items():
    raw = path.read_text()
    deps[name] = [x for x in re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)", raw, re.M)
                  if x in sources]
order, queued = [], set()
def visit(name):
    if name in order:
        return
    if name not in deps:
        raise SystemExit(f"Required Lean module missing: {name}")
    if name in queued:
        raise SystemExit(f"Import cycle: {name}")
    queued.add(name)
    for dep in deps[name]:
        visit(dep)
    order.append(name)
    queued.remove(name)
for target in targets:
    visit(target)
subprocess.run(["lean", "--version"], check=True)
with tempfile.TemporaryDirectory(prefix="qrac-log-build-") as tmp:
    merged = tmp + (os.pathsep + os.environ["LEAN_PATH"] if os.environ.get("LEAN_PATH") else "")
    env = dict(os.environ, LEAN_PATH=merged)
    for name in order:
        source = sources[name]
        here = Path(tmp) / (name + ".lean")
        shutil.copyfile(source, here)
        cmd = ["lean", "-j", "1", "-o", name + ".olean", name + ".lean"]
        print("$", " ".join(cmd), flush=True)
        r = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True)
        output = r.stdout + r.stderr
        print(output, end="", flush=True)
        if r.returncode or "sorryAx" in output or "declaration uses 'sorry'" in output:
            raise SystemExit(f"Verification failed for {name}.")
print("All selected modules built from a clean directory.", flush=True)
