"""Compile project modules in dependency order and inspect their kernel assumptions."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent


def default_modules():
    modules = (ROOT / "modules.txt").read_text(encoding="utf-8").split()
    sources = {".".join(p.relative_to(ROOT).with_suffix("").parts)
               for p in (ROOT / "PrefixSharing").rglob("*.lean")}
    entry = (ROOT / "PrefixSharing.lean").read_text(encoding="utf-8").splitlines()
    imports = {line.removeprefix("import ") for line in entry if line.startswith("import ")}
    if (sources != imports or len(modules) != len(set(modules))
            or set(modules) != sources | {"PrefixSharing", "Audit"} or modules[-2:] != ["PrefixSharing", "Audit"]):
        raise ValueError("The source tree, import entry point and audited build list disagree.")
    return modules


def compile_project(lean, output, modules):
    packages = ROOT / ".lake" / "packages"
    if not (packages / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib").is_dir():
        raise SystemExit("Mathlib's cached objects are missing. From the lean directory run "
                         "python -B run_limited.py lake exe cache get, then retry.")
    executable = shutil.which(lean)
    if executable is None:
        raise FileNotFoundError(f"Lean executable unavailable: {lean}")
    lean = str(Path(executable).resolve())
    libraries = [p / ".lake" / "build" / "lib" / "lean" for p in sorted(packages.iterdir())]
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [output, *libraries])
    env["PATH"] = str(Path(lean).resolve().parent) + os.pathsep + env["PATH"]
    cmd = [lean, "-j1", "-M4096", "-DwarningAsError=true", "-R", str(ROOT)]
    from run_limited import run_kernel_child
    peak = run_kernel_child([lean, "--version"], ROOT, env)
    for module in modules:
        path = Path(*module.split("."))
        source = ROOT / path.with_suffix(".lean")
        target = output / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {module}", flush=True)
        peak = max(peak, run_kernel_child([*cmd, "-o", str(target), str(source)], ROOT, env))
    print(f"Largest compiler peak resident working set: {peak} bytes", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    bundled = ROOT / "toolchain" / "bin" / "lean.exe"
    parser.add_argument("--lean", default=str(bundled) if bundled.is_file() else shutil.which("lean") or "lean")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--incremental", action="store_true",
                        help="Keep local project objects between development runs.")
    parser.add_argument("--save-objects", action="store_true",
                        help="Copy the fully audited objects to the local Lake build directory.")
    parser.add_argument("modules", nargs="*",
                        help="Explicit module order for development. Default checks the full package.")
    args = parser.parse_args()
    if args.save_objects and (args.incremental or args.modules):
        parser.error("--save-objects requires the full clean audited build.")
    if not args.worker:
        if os.name != "nt":
            raise SystemExit("On Linux or macOS, follow the Lake commands in the submission README.")
        sys.exit(subprocess.call([sys.executable, "-B", str(ROOT / "run_limited.py"),
                                  "--verification", sys.executable, "-B", __file__, "--worker", *sys.argv[1:]]))
    from run_limited import require_project_job
    require_project_job()
    modules = args.modules or default_modules()
    if args.incremental:
        compile_project(args.lean, ROOT / ".lake" / "dev-objects", modules)
    else:
        with tempfile.TemporaryDirectory(prefix="prefix-sharing-proof-") as tmp:
            compile_project(args.lean, Path(tmp), modules)
            if args.save_objects:
                destination = ROOT / ".lake" / "build" / "lib" / "lean"
                shutil.copytree(tmp, destination, dirs_exist_ok=True)
                print(f"Saved {len(modules)} checked project objects.", flush=True)
