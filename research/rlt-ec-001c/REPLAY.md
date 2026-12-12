# RLT-EC-001C — Bounded VPS replay

The replay reuses the VPS environment of RLT-EC-001B: Lean v4.33.0, the repository's single
pinned Mathlib checkout, and the comparator / lean4export / landrun / nanoda builds. It never
rebuilds Mathlib, and it rebuilds the formalization only if the 001B build is absent.

## Resources

| Step | Recorded on the 001C VM (2 CPU, 8 GiB) |
|---|---|
| Library + `Challenge.Basic` (already built) | no-op, under 1 min |
| Research package (`RLTEC001C.Bridges` + 40 fixtures) | about 2 min; `lean/.lake` 210 MiB |
| Bridge audit / kernel evidence / DefDeps | about 25 s / 25 s / 55 s |
| Comparator suite, Lean kernel (28 runs) | 2,724 s total (58–178 s per run); peak child RSS 5,185 MiB |
| Dual-kernel pass (12 accepting runs) | 1,395 s total; peak child RSS 5,043 MiB |
| Disk | no second Mathlib: `lean/lakefile.toml` sets `packagesDir = "../../../.lake/packages"` |

If the formalization must be built from scratch, add about 35 minutes (001A) and use the
official Mathlib cache (`lake exe cache get`). 8 GiB of RAM suffices for the fixture suite;
the full 957-theorem comparator run needs about 12 GiB (001A).

## Procedure

```sh
# 0. Checkout (non-root user, as in 001B)
git clone https://github.com/thinkthoughts/EnumerativeCombinatorics
cd EnumerativeCombinatorics
git checkout rlt-ec-001c          # publication commit: see EVIDENCE.md
git log --oneline -4              # expect: publication, fabee61 (registration), ce51ae0, 8730b2c
export PATH=$HOME/.elan/bin:$PATH

# 1. Tool pins (reuse the 001B builds if present)
#    comparator  c0c5a52d2aff92b457c3e5ed4a68c1ebc5795809   (lake build lean4export comparator)
#    lean4export 15f6055e299ad5b89345e533cc2192f4cc00f659   (pinned by the comparator manifest)
#    landrun     573aa723afb16bb1da2dbe24fc00df46cd0ad13b   (go build ./cmd/landrun)
#    nanoda      7aa17cf6d5aca6a298db935f5a317076db2d1e25   (cargo build --release --bin nanoda_bin)
export COMPARATOR=/path/to/comparator/.lake/build/bin/comparator
export COMPARATOR_LEAN4EXPORT=/path/to/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export
export COMPARATOR_LANDRUN=/path/to/landrun
export COMPARATOR_NANODA=/path/to/nanoda_lib/target/release/nanoda_bin

# 2. Library environment (reuse the 001B .lake if present; otherwise:)
lake exe cache get

# 3. Gates 1-9: identities, builds, bridges, axiom audit, kernel evidence, forbidden-construct
#    screen, fixture regeneration, comparator suite, records, SHA-256 manifest.
#    Lean kernel only:
RLT_SYSTEMD_RUN=1 bash research/rlt-ec-001c/scripts/replay.sh; echo "failed gates: $?"
#    Lean + nanoda for every run:
RLT_SYSTEMD_RUN=1 RLT_ENABLE_NANODA=1 bash research/rlt-ec-001c/scripts/replay.sh
```

`replay.sh` exits with the number of failed gates and writes `research/rlt-ec-001c/logs/replay/`.
Gate results are printed as PASS, FAIL or NOT RUN, one line per gate (`gates.txt`).
`RLT_SKIP_SUITE=1` skips the comparator suite (gate 7 reports NOT RUN).

For a single comparator experiment:

```sh
python3 -I research/rlt-ec-001c/scripts/run_suite.py research/rlt-ec-001c T2-HOOK-04
```

## Deterministic and variable outputs

| Deterministic (checked byte for byte; `SHA256SUMS`) | Variable (provenance only; `SHA256SUMS-LOGS`) |
|---|---|
| Lean sources (`lean/RLTEC001C/Bridges.lean`, `Audit.lean`, `KernelEvidence.lean`, `DefDeps.lean`), `lean/lakefile.toml`, `lean/lake-manifest.json` | `logs/**` (build, audit, evidence, comparator outputs, timings) |
| `mutations/registry.json`, `mutations/fixtures-manifest.json`, all 40 fixture modules | `comparator-results.json`, `comparator-results-dual.json` (contain elapsed times) |
| `DEFINITION-DEPENDENCIES.tsv`, `data/*.tsv`, `data/count-reconciliation.json` | `mutations/configs/*.json` (written per run) |
| `CORRESPONDENCE.tsv`, `MUTATIONS.tsv`, documents, scripts | |

Gate 6 regenerates the fixtures and requires byte identity with the registered set; gate 8
regenerates the dependency records and requires byte identity with the committed records.
The observed classifications in `MUTATIONS.tsv` are deterministic; regenerate them with
`python3 -I research/rlt-ec-001c/scripts/fill_mutations.py research/rlt-ec-001c research/rlt-ec-001c/logs/replay/kernel-evidence.log`.
