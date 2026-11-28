# Online Prefix Sharing with a Lookahead Window

Zhiyu Xiong (熊致宇) · xzy0826@mail.ustc.edu.cn

[Read the paper](Online-Prefix-Sharing.pdf) · [LaTeX source](manuscript/main.tex) · [Lean audit](lean/Audit.lean) · [Numerical supplement](reproducibility/)

Start each of the three sections below in the directory containing this README.

## Lean 4 verification

Install Git and elan with Lake on your path. The project selects Lean 4.36.0 and pins Mathlib and its dependencies in the Lake manifest. On the first run, `lake exe cache get` fetches the locked dependencies into `.lake/packages/` and downloads their compiled objects. Allow network access for this step and wait for it to finish before starting the audit. [Toolchain](lean/lean-toolchain) · [Dependency manifest](lean/lake-manifest.json)

**Windows (PowerShell).** With Python 3.10 or later, run the following. The launcher enforces a 32,000,000,000-byte aggregate commit limit on each command tree. The verifier invokes the toolchain executable returned by elan and compiles the project modules one at a time. [Verifier](lean/check.py) · [Memory limiter](lean/run_limited.py)

```powershell
cd lean
python -B run_limited.py lake exe cache get
python -B check.py --lean (elan which lean)
```

**Linux and macOS.** Lake builds the project library. The last command runs the separate audit and prints the checked declarations and their assumptions.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

For a hard 32 GB limit on Linux with systemd and cgroup v2, the following command runs all three steps in one memory-limited scope from `lean/`. On macOS, use a memory-limited Linux VM with swap disabled if the same hard cap is required.

```sh
systemd-run --user --scope -p MemoryMax=32000000000 -p MemorySwapMax=0 sh -ec 'lake exe cache get && lake build && lake env lean Audit.lean'
```

The audit prints `PROVED` for results such as the exponential-clock expected-cost bound and the strict window-constant inequality. It prints `IMPLICATION` for the deduction of Corollary 6.3 assuming Theorem 6.2, and `STATEMENT` for proposition definitions whose full proofs are in the paper, including the main persistent-cache, polynomial-time and capacity theorems. A successful audit ends with `PASS.` [Library entry point](lean/PrefixSharing.lean) · [Audit](lean/Audit.lean)

## Numerical checks

Use Python 3.10 or later. The four-request path verifier also imports NumPy. Run `python -m pip install numpy` in your Python environment if needed. On systems where Python is named `python3`, substitute `python3` below.

```sh
cd reproducibility

# Table 2, all nine traces and all four window sizes
python -B trace_audit.py

# Table 3, three requests, W = 1 and 2
python -B diagonal-unit/finite_minimax.py --extended

# Table 3, four requests, W = 1 and 2
python -B diagonal-unit/finite_four_paths.py --k 2 --window 1
python -B diagonal-unit/finite_four_paths.py --k 2 --window 2
python -B diagonal-unit/finite_four_paths.py --k 3 --window 1
python -B diagonal-unit/finite_four_paths.py --k 3 --window 2
python -B diagonal-unit/finite_four_paths.py --k 4 --window 1
python -B diagonal-unit/finite_four_paths.py --k 4 --window 2

# Table 3, four requests, W = 3
python -B diagonal-unit/finite_four.py --k 2
python -B diagonal-unit/finite_four.py --k 3
python -B diagonal-unit/finite_four.py --k 4

# Finite checks for the revised proofs and the trace-chain criterion
python -B verify_revision.py
```

The last four columns printed by the trace audit give the Table 2 ratios in window order `1, 32, 512, n`, rounded upward to three decimal places. For Table 3 with three requests and a three-slot window, all requests are visible at the outset, so each value in that column is exactly 1. The other table entries use the supplied rational certificates. Table 4 gives the remaining scripts relative to `reproducibility/`. [Trace inputs and manifest](reproducibility/data/he-v2/) · [Four-request path certificates](reproducibility/diagonal-unit/finite-four-certificates.json)

## Build the manuscript PDF

Use pdfLaTeX from TeX Live or MiKTeX with the packages imported by the preamble, including CJK and the Arphic Type 1 fonts (`gbsn`) for the author's name. Run three passes to populate the contents and resolve page and theorem references. [Preamble](manuscript/preamble.tex)

```sh
cd manuscript
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

From `manuscript/`, copy the result to the submission root with `cp main.pdf ../Online-Prefix-Sharing.pdf` on Linux or macOS, or `Copy-Item main.pdf ../Online-Prefix-Sharing.pdf -Force` in PowerShell.
