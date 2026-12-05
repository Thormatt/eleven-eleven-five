# Reproducing the (11,11,5) residual theorem

`Proofs.Beal.ElevenResidual.eleven_residual` states, over the integers: if
a¹¹ + b¹¹ = c⁵ with abc ≠ 0 and gcd(a, b, c) = 1, and 10 ∣ ab, then 11 ∣ a + b.

From a clean checkout, with [elan](https://github.com/leanprover/elan), git, python3 and about 25 GB free (Mathlib about 7 GB, the build about 15 GB, of which 9 GB is generated C):

```sh
repro/reproduce.sh            # logs go to repro-logs-<UTC time>/; exit status 0 means every step passed
```

It fetches the prebuilt Mathlib for the pinned revision, builds the theorem, scans its 389-module
import closure for `sorry`, axioms and kernel bypasses, re-checks every closure module with
`leanchecker`, and checks that `repro/StatementCheck.lean` closes the target statement with exactly
`propext`, `Classical.choice` and `Quot.sound`. Mathlib itself is taken from its cache and is not replayed.

Linux in Docker, testing exactly one commit:

```sh
C=$(git rev-parse HEAD); D=$(mktemp -d); git bundle create "$D/repo.bundle" HEAD
docker build -t eleven-repro --build-arg COMMIT="$C" -f repro/Dockerfile "$D"
O="$PWD/repro-out-$(date -u +%Y%m%dT%H%M%SZ)"; mkdir "$O"   # a fresh, empty log folder per run
docker run --rm -e LEAN_NUM_THREADS=1 -v "$O:/home/lean/logs" eleven-repro   # one module at a time: some need 5 GB RAM
```
