# Rebuilding the evidence

The main theorems in [Explicit.lean](lean/Explicit.lean) express exact partition ranks for every $n\ge 2$ and every field. Both conclusions use `IsLeast`, which includes existence of a decomposition of the specified length and minimality among all decompositions. In `matching_partition_rank`, check the biconditional for support and the quantifier over nonzero weights in the same field. In `permanent_partition_rank`, check the coefficient function and the field test `(2 : K) = 0`.

## Lean

Use Bash, Git, elan and a SHA-256 utility (`sha256sum` or `shasum`). [lean-toolchain](lean-toolchain) specifies Lean 4.33.1. [lake-manifest.json](lake-manifest.json) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and fixes the transitive dependencies. Allow several GB for the cache. From the repository root run

```sh
lake exe cache get
bash scripts/verify.sh
```

The [wrapper](scripts/verify.sh) checks the [proof manifest](evidence/lean.sha256) and starts the [checker](lean/check.sh) under Lake. The checker builds the 38 modules in dependency order in a fresh temporary directory with warnings treated as errors. It checks the names and order of the printed dependencies against each source, accepting only `propext`, `Classical.choice`, `Quot.sound` and empty axiom lists. It also checks that every Lean file in the directory was included. Run the script explicitly. A plain `lake build` skips these checks.

The [recorded run](evidence/lean.log) contains the Lean version and 199 axiom reports. The release used a preinstalled matching Mathlib cache with `bash scripts/verify.sh --env`. Use that option only with the correct compiler and dependency paths already supplied in `PATH` and `LEAN_PATH`. The log records the checker output after the manifest check. A log cannot establish correctness on its own.

To inspect the proof, start from the two theorem statements, then read the translation in [Tables.lean](lean/Tables.lean) and the case split in [Classification.lean](lean/Classification.lean). [The paper](paper/paper.md) maps the intervening arguments to modules. In particular, the lower bound for the prescribed support is proved within the package.

## Examples and file integrity

The small [example script](scripts/examples.py) uses only the Python standard library. It checks the paired construction at every assignment for a fixed nonzero weight matrix at sizes four and six modulo 2, 3 and 5. It also checks the disjoint-swap identity in the first example of the paper, including failure after one coefficient is doubled in odd characteristic. These are illustrations. The proof has no dependency on their output.

```sh
python3 scripts/examples.py | diff -u evidence/examples.log -
shasum -a 256 -c evidence/artifacts.sha256
```

The second command checks the other release files, including the proof manifest and the typeset PDF. On systems with GNU coreutils use `sha256sum --check evidence/artifacts.sha256`. Check the distributed files before regenerating the PDF.

## Typeset the paper

[paper.md](paper/paper.md) includes the bibliography and AI disclosure. The PDF uses the title and running heads in [results.json](metadata/results.json). Use Python 3.11 or later, Pandoc 3, and TeX Live with pdfLaTeX, Palatino and Helvetica.

```sh
python3 -m venv .venv
.venv/bin/pip install -r paper/requirements.txt
.venv/bin/python paper/render.py
```

Font metrics, layout, timestamps and PDF metadata can vary between builds.
