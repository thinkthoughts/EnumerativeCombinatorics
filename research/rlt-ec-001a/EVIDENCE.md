# RLT-EC-001A — Evidence summary

Baseline `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`; full discussion in `ASSESSMENT.md`;
replay in `REPLAY.md`; pins in `MANIFEST.json`.

| Evidence item | Command / file | Outcome | Log |
|---|---|---|---|
| Mathlib cache | `lake exe cache get` | exit 0, 103 s, 8690 files | `logs/cache-get.log` |
| Library build | `lake build EnumerativeCombinatorics` | exit 0, 2040 s, 9179 jobs, 0 warnings, peak 2641 MiB | `logs/build.log`, `logs/build.meta`, `logs/mem-samples.txt` |
| Axiom audit | `lake env lean lean/AxiomAudit.lean` | exit 0, 22 s; 957 checked, 0 missing, 0 nonstandard | `logs/axiom-audit.log` |
| Comparator run 1 | `lake env comparator Comparator/comparator.json` (no swap) | exit 137 (OOM) at 393 s | `logs/comparator-run1-oom.log`, `logs/comparator-run1-*.txt/meta` |
| Comparator run 2 | same, with 12 GiB swap | exit 0, 581 s; "Lean default kernel accepts the solution"; "Your solution is okay!"; peak 5631 MiB RAM + 2600 MiB swap | `logs/comparator.log`, `logs/comparator.meta`, `logs/comparator-mem.txt` |
| Static counts | `scripts/count_entries.py` | 2,598 labels / 2,692 occurrences / 957 challenge theorems | `counts.json` |
| Challenge → label map | `scripts/map_challenge_labels.py` | 855/957 labelled, 852 distinct labels | `challenge-label-map.json` |
| Numerical checks | `scripts/numeric_checks.py` | hook length 97/97, Möbius 10/10 trials, Lagrange 169/169 | `numeric-checks.json` |

## Classification by dimension

- **Kernel acceptance (K):** PASS — build, axiom audit, comparator kernel replay (single kernel).
- **Challenge correspondence (C):** PASS for all 957 statements, under the weakened trust model of
  ASSESSMENT §3.3 (pre-built Solution, root, no systemd-run wrapper, Landlock ABI v7).
- **Textbook fidelity (T):** three examples reviewed against the standard form of each result and
  Stanley's errata — consistent, with one generalization (Möbius: ring for field) and one extra,
  equivalent conjunct (Lagrange). Page-level comparison BLOCKED (book text unavailable). Other
  954 statements NOT RUN.
- **Numerical (N):** PASS on all three examples; evidence only.
- **Counts:** 957 PASS · 2,598 PASS · 910 BLOCKED · 2,766 BLOCKED.

## Sources consulted

- Stanley, EC1 2nd-edition errata, version of 17 August 2025 (math.mit.edu/~rstan/ec/errata_2ed.pdf).
- Stanley, EC2 Supplement, original 1999 edition, version of 30 June 2023 (math.mit.edu/~rstan/ec/ec2supp.pdf).
- Stanley, Errata for EC2 second edition (2024), version of 22 August 2026 (math.mit.edu/~rstan/ec/ec2supp3.pdf).
- Comparator README at `leanprover/comparator` (assumptions list, deprecation notice).
- Unreachable from this session: `enumerativecombinatorics.axiommath.ai` blueprint; book text of EC1/EC2.
