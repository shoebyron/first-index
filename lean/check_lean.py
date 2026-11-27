"""Rebuild every included Lean module in a fresh directory; use lake env python3 check_lean.py."""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

root = Path(__file__).resolve().parent
sources = {str(p.relative_to(root).with_suffix("")).replace(os.sep, "."): p
           for p in sorted([*root.glob("*.lean"), *(root / "Conjectures").glob("*.lean")])}
imports = {m: {s for s in re.findall(r"^import\s+([\w.]+)", p.read_text(), re.M) if s in sources}
           for m, p in sources.items()}
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

def main():
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.35.0," not in version:
        raise SystemExit(f"Expected the tagged Lean 4.35.0 release. Got {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="first-index-recheck-") as temporary:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temporary, env.get("LEAN_PATH")]))
        def build(module):
            target = Path(temporary, *module.split(".")).with_suffix(".olean")
            target.parent.mkdir(exist_ok=True, parents=True)
            args = [lean, "-j1", "-M4500", "-DwarningAsError=true",
                    "-o", str(target), str(sources[module].relative_to(root))]
            result = subprocess.run(args, cwd=root, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(f"{module} failed\n{result.stdout}")
            for ax in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout):
                unexpected = set(map(str.strip, ax.split(","))) - allowed_axioms
                if unexpected:
                    raise RuntimeError(f"Unexpected axioms in {module}: {unexpected}")
            return f"PASS {module}\n" + result.stdout
        done = set()
        with ThreadPoolExecutor(max_workers=3) as workers:
            while len(done) < len(sources):
                batch = sorted(m for m, deps in imports.items() if m not in done and deps <= done)
                if not batch:
                    raise RuntimeError("Cyclic local import dependency")
                for output in workers.map(build, batch):
                    print(output, end="", flush=True)
                done.update(batch)
    print(f"Checked all {len(sources)} project modules from source.")

if __name__ == "__main__":
    main()
