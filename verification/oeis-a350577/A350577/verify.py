"""Build the A350577 proof with a matching Lean, Mathlib, and verified GRH library."""

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CATALOG = "OMAStatements.S_oeis_a350577"
REDUCTION = "OMAReductions.R_oeis_a350577_R1"
FINAL = "A350577.H1"
PUBLIC_FILES = {
    CATALOG: ("statements/oeis-a350577.lean", "5512f027e9095e7aaa85da5dbcc62dcbc7179dd6"),
    REDUCTION: ("reductions/oeis-a350577.R1.lean", "c5daaba79302410be4430c4f986992290f4f559d"),
}


def read_public_source(repo, module):
    filename, expected = PUBLIC_FILES[module]
    data = (repo / filename).read_bytes().replace(b"\r\n", b"\n")
    digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if digest != expected:
        raise ValueError(f"Unexpected Git blob for {filename}: {digest}")
    return data


def local_sources(repo, root):
    contents = {m: read_public_source(repo, m) for m in PUBLIC_FILES}
    contents.update({f"A350577.{p.stem}": p.read_bytes() for p in HERE.glob("*.lean")})
    deps = {}
    needed = {root}
    while needed:
        module = needed.pop()
        imports = re.findall(rb"^import ([\w.]+)", contents[module], re.MULTILINE)
        deps[module] = {name.decode() for name in imports if name.decode() in contents}
        needed.update(deps[module] - deps.keys())
    return {m: contents[m] for m in deps}, deps


def single_file(contents, deps):
    """Inline the problem-specific modules. Mathlib and the certified GRH module remain imports."""
    parts = ["import " + CATALOG, "import Mathlib", "import Main", "",
             "-- OEIS A350577. The GRH import supplies Dirichlet half-plane nonvanishing."]
    seen = {CATALOG}
    while seen != contents.keys():
        ready = sorted(m for m in contents if m not in seen and deps[m] <= seen)
        if not ready:
            raise ValueError("Cannot order the proof modules")
        for module in ready:
            text = contents[module].decode("utf-8").replace("\r\n", "\n")
            body = re.sub(r"(?m)^import\s+[\w.]+[^\n]*\n", "", text).strip()
            parts.extend(["", "-- " + module, "section", body, "end"])
            seen.add(module)
    return ("\n".join(parts) + "\n").encode("utf-8")


def check_axioms(output, names):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axioms = {}
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", output)
        if not match:
            raise ValueError(f"Missing axiom report for {name}")
        used = {a.strip() for a in match[1].split(",") if a.strip()}
        if used - allowed:
            raise ValueError(f"Unexpected axioms for {name}: {used - allowed}")
        axioms[name] = sorted(used)
    return axioms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path, help="Lean executable for the supplied libraries")
    parser.add_argument("--packages", required=True, type=Path, help="Lake packages directory containing Mathlib")
    parser.add_argument("--grh-lib", required=True, type=Path, help="Built library directory containing Main.olean")
    parser.add_argument("--build-dir", required=True, type=Path, help="Working directory for this compiler version")
    parser.add_argument("--oma-repo", type=Path, default=HERE.parent / "open-math-agents")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    lean = args.lean.resolve(strict=True)
    packages = args.packages.resolve(strict=True)
    grh_lib = args.grh_lib.resolve()
    work = args.build_dir.resolve()
    src, lib, logs = (work / name for name in ("src", "lib", "logs"))
    logs.mkdir(parents=True, exist_ok=True)
    lib.mkdir(parents=True, exist_ok=True)
    if not (grh_lib / "Main.olean").is_file():
        raise FileNotFoundError(f"The verified GRH module is missing from {grh_lib}")
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise FileNotFoundError("Missing built Mathlib in the supplied Lake packages")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [lib, grh_lib] +
        [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir()]))
    version = subprocess.check_output([str(lean), "--version"], encoding="utf-8").strip()
    mathlib = subprocess.check_output(["git", "-C", str(packages / "mathlib"), "rev-parse", "HEAD"],
                                      encoding="utf-8").strip()
    print(version, "Mathlib", mathlib, sep="\n", flush=True)
    contents, deps = local_sources(args.oma_repo, FINAL)
    for module, data in contents.items():
        target = src.joinpath(*module.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)

    def run_lean(arguments):
        flags = subprocess.CREATE_NO_WINDOW | subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
        return subprocess.run([str(lean), "-j2", *arguments], cwd=src, env=env, creationflags=flags,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")

    def compile_module(module):
        relative = Path(*module.split("."))
        output = (lib / relative).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        result = run_lean(["-o", str(output), str(relative.with_suffix(".lean"))])
        (logs / (module + ".log")).write_text(result.stdout, encoding="utf-8")
        if result.returncode:
            raise RuntimeError(f"{module}\n{result.stdout}")
        print("Checked", module, flush=True)

    remaining, finished, workers = set(contents), set(), {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while remaining or workers:
            ready = sorted(m for m in remaining if deps[m] <= finished)
            for module in ready[:args.jobs - len(workers)]:
                remaining.remove(module)
                workers[pool.submit(compile_module, module)] = module
            if not workers:
                raise ValueError(f"Unresolved module dependencies: {sorted(remaining)}")
            done, _ = concurrent.futures.wait(workers, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                future.result()
                finished.add(workers.pop(future))

    audited = ["LFunction_ne_zero_of_half_lt_re", "A350577.prime_estimate", "OMA.solution"]
    audit = ("import A350577.H1\n"
             "example : OMA.R_oeis_a350577_R1.H1 := A350577.prime_estimate\n"
             "example : type_of% @_root_.OMA.S_oeis_a350577.main := _root_.OMA.solution\n"
             + "".join(f"#print axioms {name}\n" for name in audited))
    (src / "Audit.lean").write_text(audit, encoding="utf-8")
    result = run_lean(["Audit.lean"])
    (logs / "Audit.log").write_text(result.stdout, encoding="utf-8")
    print(result.stdout, flush=True)
    if result.returncode:
        return result.returncode
    axioms = check_axioms(result.stdout, audited)
    export = single_file(contents, deps)
    (work / "oeis-a350577.lean").write_bytes(export)
    (src / "SingleFileAudit.lean").write_bytes(export + audit.partition("\n")[2].encode("utf-8"))
    checked = run_lean(["SingleFileAudit.lean"])
    (logs / "SingleFileAudit.log").write_text(checked.stdout, encoding="utf-8")
    if checked.returncode:
        raise RuntimeError(checked.stdout)
    if check_axioms(checked.stdout, audited) != axioms:
        raise ValueError("The single-file proof audit differs from the modular proof audit")
    print("Checked the single-file proof and its axiom audit.", flush=True)
    report = {"lean": version, "mathlib": mathlib, "axioms": axioms,
              "grh_entrypoint_sha256": hashlib.sha256((grh_lib / "Main.olean").read_bytes()).hexdigest(),
              "single_file_sha256": hashlib.sha256(export).hexdigest(),
              "upstream_blobs": {m: v[1] for m, v in PUBLIC_FILES.items()},
              "sources_sha256": {m: hashlib.sha256(data).hexdigest() for m, data in sorted(contents.items())}}
    (work / "verification.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
