"""Replay the exact upstream graph-reduction closure plus our conditional bridge."""
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(sys.argv[1]).resolve()
bridge = Path(sys.argv[2]).resolve()
src = root / "proof"
manifest = {}
for line in (root / "sources.sha256").read_text().splitlines():
    digest, path = line.split(maxsplit=1)
    manifest[Path(path).name] = digest
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = ["V70.cap_of_no_omission", "V70.reduction", "V70.uniform_of_exclusion", "V70.band_gate", "V70.property_of_exclusion", "V70.cutoff998_of_exclusion"]
with tempfile.TemporaryDirectory(prefix="v70-") as directory:
    build = Path(directory)
    env = {k:v for k,v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env.update(LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    def run(*cmd):
        p = subprocess.run(cmd, cwd=src, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(p.stdout, end="", flush=True)
        if p.returncode or "sorryAx" in p.stdout:
            raise RuntimeError(f"failed: {cmd}")
        return p.stdout
    assert run("lean","--githash").strip() == "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
    seen = set()
    def compile_module(name):
        if name in seen:
            return
        f = src / (name + ".lean")
        assert hashlib.sha256(f.read_bytes()).hexdigest() == manifest[f.name]
        for dep in re.findall(r"^import (\w+)\s*$", f.read_text(), re.M):
            if dep != "Init":
                compile_module(dep)
        run("lean","-j1","-s65536","-DwarningAsError=true","-o",str(build/(name+".olean")),f.name)
        seen.add(name)
        print(f"BUILD {len(seen)} {name}", flush=True)
    for dep in ("Reduced","Counting"):
        compile_module(dep)
    # Copy only our small bridge into the temporary build; upstream remains unchanged.
    target = build / "TerminalGate.lean"
    target.write_bytes(bridge.read_bytes())
    # Lean requires the input to live under the current root.
    result = subprocess.run(["lean","-j1","-s65536","-DwarningAsError=true","-o","TerminalGate.olean","TerminalGate.lean"],
        cwd=build,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(result.stdout,end="",flush=True)
    assert result.returncode == 0 and "sorryAx" not in result.stdout
    for name in names:
        m = re.search(r"'"+re.escape(name)+r"' depends on axioms: \[(.*?)\]",result.stdout)
        assert m and set(m[1].split(", ")).issubset(allowed),name
    fresh = run("leanchecker", "--verbose", "--fresh", "TerminalGate")
    assert "replaying TerminalGate with --fresh" in fresh
    print("PASS conditional terminal bridge and fresh kernel replay; NOT a proof of FrameExclusion(998)")
