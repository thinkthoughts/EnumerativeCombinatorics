# RLT-EC-001A — Replay instructions

These commands reproduce every result in `ASSESSMENT.md` from the pinned baseline. They were run
on a 2-CPU, 8 GiB Linux x86_64 VM (Landlock ABI v7) as `root`. Expected outputs are recorded in
`logs/`, `counts.json` and `numeric-checks.json`.

## 0. Checkout

```sh
git clone https://github.com/thinkthoughts/EnumerativeCombinatorics
cd EnumerativeCombinatorics
git checkout rlt-ec-001a          # assessment branch
git diff --stat 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa -- . ':!research'   # expect: empty
sha256sum Challenge/Basic.lean Comparator/comparator.json   # compare with MANIFEST.json
```

## 1. Toolchain and Mathlib cache

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
lean --version                    # Lean (version 4.33.0, ..., commit d8b18978322d...)
lake exe cache get                # 8690 Mathlib files; recorded: exit 0, 103 s
```

## 2. Library build (kernel acceptance of the library)

```sh
lake build EnumerativeCombinatorics 2>&1 | tee logs/build.log
```

Recorded: exit 0, 2040 s wall clock, 9179 jobs, 0 warnings, peak sampled RAM 2641 MiB
(30 s sampling, `logs/mem-samples.txt`).

## 3. Axiom audit over the built environment

```sh
python3 -I research/rlt-ec-001a/scripts/gen_axiom_audit.py . > research/rlt-ec-001a/lean/AxiomAudit.lean
lake env lean research/rlt-ec-001a/lean/AxiomAudit.lean
```

Recorded: exit 0, 22 s, `RLT-AXIOM-AUDIT checked=957 missing=0 nonstandard=0`.

## 4. Comparator (formal challenge correspondence)

Comparator was deprecated upstream in favour of `lake comparator` from Lean v4.35.0. This project
pins v4.33.0, so the replay uses the last comparator commit on v4.33.0.

```sh
git clone https://github.com/leanprover/comparator && cd comparator
git checkout c0c5a52d2aff92b457c3e5ed4a68c1ebc5795809      # lean4:v4.33.0
lake build lean4export comparator
cd .. && git clone https://github.com/Zouuup/landrun && cd landrun
git checkout 573aa723afb16bb1da2dbe24fc00df46cd0ad13b
go build -o ~/bin/landrun ./cmd/landrun

cd /path/to/EnumerativeCombinatorics
export COMPARATOR_LANDRUN=~/bin/landrun
export COMPARATOR_LEAN4EXPORT=/path/to/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export
lake env /path/to/comparator/.lake/build/bin/comparator Comparator/comparator.json
```

Memory: on 8 GiB without swap the comparator was killed by the OOM killer after both exports
(run 1, exit 137, `logs/comparator-run1-*`). Provide about 12 GiB of RAM, or add swap:

```sh
fallocate -l 12G /swapfile && chmod 600 /swapfile && mkswap /swapfile && swapon /swapfile
```

The upstream README recommends wrapping the call in
`systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pty ...`; that wrapper needs a
user systemd bus, which this VM lacks ("Failed to connect to bus"). For a stronger replay, run on a
host with a user session, as a non-root user, from a fresh clone in which nothing has been built
before the comparator (see ASSESSMENT.md §3.3).

## 5. Static counts and numerical checks

```sh
python3 -I research/rlt-ec-001a/scripts/count_entries.py .   # compare with counts.json
python3 -I research/rlt-ec-001a/scripts/numeric_checks.py    # compare with numeric-checks.json
```
