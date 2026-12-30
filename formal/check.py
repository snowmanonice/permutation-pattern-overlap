# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 snowmanonice
"""Replay the finite Lean results from source, including a transitive axiom audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parent
VERSION = "4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MANIFEST = "1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03"
REGISTRY = "8a996b642f87380d1fd98d5e5764b672fcdc74ba"
RAW = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/" + REGISTRY
DEPENDENCIES = [
    ("statements/oeis-a371823.lean", "OMAStatements/S_oeis_a371823.lean",
     "857b93d976d61b6ff85e5635a36b7369fb28f30912c473bc4b68f1886a39a9b6"),
    ("reductions/oeis-a371823.R2.lean", "OMAReductions/R_oeis_a371823_R2.lean",
     "929ab38f7ae4f51c6b281bb5ac449f21df9288d24f36248e8691b0a22d6ea129"),
    ("reductions/oeis-a371823.R2.H2.R2.lean", "OMAReductions/R_oeis_a371823_R2_H2_R2.lean",
     "5c172ab764cbc8bc7fbafe1fe4712a724567d37f7dc5f91d6da1990bc5d92070"),
]
# In dependency order. The values count named theorems and lemmas only.
MODULES = {
    "Encoding": 8, "Exchange": 7, "Overlap": 4, "Zones": 6, "Bridge": 5,
    "Switch": 4, "Finite": 2, "Capacity": 4, "InitialOrder": 5,
    "Combined": 45, "Density": 25, "GridRecovery": 25, "History": 22,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
UNSAFE = re.compile(r"\b(sorry|sorryAx|axiom|admit|native_decide|unsafe|implemented_by)\b")


def ensure(condition, explanation):
    if not condition:
        raise SystemExit(explanation)


def digest(blob):
    return hashlib.sha256(blob.replace(b"\r\n", b"\n")).hexdigest()


def dependencies(registry, work):
    for path, dest, checksum in DEPENDENCIES:
        if registry is None:  # only reachable with --fetch
            with urllib.request.urlopen(f"{RAW}/{path}", timeout=60) as src:
                data = src.read(1_000_000)
        else:
            source = registry / path
            if not source.is_file():
                source = registry / dest
            data = source.read_bytes()
        ensure(digest(data) == checksum, f"Incorrect upstream source: {path}")
        target = work / dest
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(data.replace(b"\r\n", b"\n"))


def paths(mathlib, work, lean):
    ensure((mathlib / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
           "Wrong Mathlib toolchain")
    ensure(digest((mathlib / "lake-manifest.json").read_bytes()) == MANIFEST,
           "Wrong Mathlib dependency manifest")
    if (mathlib / ".git").exists():
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True)
        ensure(head.strip() == MATHLIB, "Wrong Mathlib commit")
    packages = mathlib / ".lake" / "packages"
    search = [work]
    for pkg in [mathlib, *sorted(packages.iterdir())]:
        lib = pkg / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            search.append(lib)
    ensure((mathlib / ".lake/build/lib/lean/Mathlib.olean").is_file(),
           "Build Mathlib or retrieve its prebuilt cache first")
    env = os.environ.copy()
    env.update(LEAN_PATH=os.pathsep.join(map(str, search)),
               PATH=str(lean.parent) + os.pathsep + env.get("PATH", ""),
               TMP=str(work), TEMP=str(work), TMPDIR=str(work))
    return env


def build(work, lean, env, threads, path, upstream=False):
    print("Checking", path, flush=True)
    command = [str(lean), f"-j{threads}", "--json", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-o", path[:-5] + ".olean", path]
    run = subprocess.run(command, cwd=work, env=env, capture_output=True)
    raw = (run.stdout + run.stderr).decode("utf-8", errors="replace")
    ensure(run.returncode == 0, f"Lean failed on {path}\n{raw}")
    records = {}
    for line in raw.splitlines():
        if not line.strip():
            continue
        info = json.loads(line)
        data = info["data"]
        if info["severity"] != "information":
            # The registry statement ends in an explicitly open conjecture.
            if (path == DEPENDENCIES[0][1] and info["severity"] == "warning"
                    and info["pos"]["line"] == 73 and "sorry" in data):
                print("  Open registry target. Its axiom is forbidden in all results.")
                continue
            raise SystemExit(f"{path} {info['severity']}: {data}")
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                             r"does not depend on any axioms)", data.strip())
        ensure(match, f"Unexpected Lean output: {data}")
        name = match.group(1)
        ax = sorted(x.strip() for x in (match.group(2) or "").split(",") if x.strip())
        ensure(set(ax) <= ALLOWED and name not in records, f"Check {name}: {ax}")
        records[name] = ax
    if upstream:
        return {}
    code = (work / path).read_text(encoding="utf-8")
    names = re.findall(r"^(?:theorem|lemma) (\w+)", code, re.M)
    requested = re.findall(r"^#print axioms ([\w.]+)$", code, re.M)
    ensure(not UNSAFE.search(code), "Forbidden token in " + path)
    ensure(len(names) == MODULES[path[:-5]] and sorted(records) == sorted(requested)
           and sorted(names) == sorted(k.split(".")[-1] for k in records),
           "Declaration and audit coverage mismatch in " + path)
    print("  verified", len(records), flush=True)
    return records


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--mathlib", required=True, type=Path, help="built Mathlib checkout")
    arg.add_argument("--lean", default="lean", help="Lean executable, default from PATH")
    arg.add_argument("--threads", type=int, default=3)
    arg.add_argument("--report", type=Path, help="write machine-readable axiom report")
    mode = arg.add_mutually_exclusive_group(required=True)
    mode.add_argument("--registry", type=Path, help="local checkout of the registry")
    mode.add_argument("--fetch", action="store_true", help="download only the three pinned files")
    args = arg.parse_args()
    ensure(args.threads > 0, "Thread count must be positive")
    exe = shutil.which(args.lean)
    ensure(exe, "Supply a path to Lean 4.33.1 with --lean")
    lean = Path(exe).absolute()
    records, sources = {}, {}
    with tempfile.TemporaryDirectory(prefix=".replay-", dir=ROOT) as folder:
        work = Path(folder).resolve()
        ensure(work.parent == ROOT, "Unexpected staging path")
        # Keep Elan on the requested toolchain even when using a temporary directory.
        (work / "lean-toolchain").write_bytes(("leanprover/lean4:v" + VERSION + "\n").encode())
        env = paths(args.mathlib.resolve(), work, lean)
        version = subprocess.check_output([str(lean), "--version"], cwd=work, env=env, text=True)
        print(version.strip(), flush=True)
        ensure("version " + VERSION + "," in version, "Wrong Lean version")
        dependencies(args.registry, work)
        for _, path, _ in DEPENDENCIES:
            build(work, lean, env, args.threads, path, True)
        for stem in MODULES:
            path = stem + ".lean"
            source = (ROOT / "lean" / path).read_bytes().replace(b"\r\n", b"\n")
            sources[path] = digest(source)
            (work / path).write_bytes(source)
            new = build(work, lean, env, args.threads, path)
            ensure(records.keys().isdisjoint(new), "Duplicate report for " + path)
            records.update(new)
    ensure(len(records) == 162, "Incomplete audit")
    if args.report:
        report = dict(lean=VERSION, mathlib=MATHLIB, registry=REGISTRY, source_sha256=sources,
                      declarations=len(records), axioms=records)
        args.report.write_bytes((json.dumps(report, sort_keys=True, indent=2) + "\n").encode())
    print("Verified", len(records), "named finite results.")


if __name__ == "__main__":
    main()
