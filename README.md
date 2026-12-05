# The residual case of x¹¹ + y¹¹ = z⁵ in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24851522.svg)](https://doi.org/10.5281/zenodo.24851522)

Registered on the [Palomar registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000059&version=1) as **PALOMAR-2026-12-05-000059** (version 1.1, commit
`2efeed9`): Palomar's own Linux run checked it with Lean's kernel and nanoda against the challenge statement.

A Lean 4 / Mathlib proof of the following theorem.

> Let a, b, c be integers with abc ≠ 0, gcd(a, b, c) = 1 and a¹¹ + b¹¹ = c⁵. If 10 divides ab,
> then 11 divides a + b.

Chen–Koutsianas and Billerey–Chen–Dieulefait–Freitas together leave open exactly this class of
primitive solutions. With their two theorems as hypotheses, Lean also derives that
x¹¹ + y¹¹ = z⁵ has no non-trivial primitive solution. That part is conditional on those two papers,
which are not formalized.

The method adapts Best–Dahmen–Freitas's treatment of x¹³ + y¹³ = z⁵. We derived the route
independently and then found that Manvir Jaswal's unrefereed preprint (October 2026) sketches the
same route in its Remark 7.12, and claims the full equation by a different argument. The formal proof
needs only that the class number of a degree-25 field is odd, and proves that without GRH. See
[NOTE.md](NOTE.md) for the mathematics and what is and is not claimed.

## Files

- `Challenge.lean`: the statement to audit. It imports one Mathlib file and uses only integer
  arithmetic, `Int.gcd` and divisibility.
- `Solution.lean`: the same theorem, proved from the development.
- `Proofs/Beal/`: the proof development, 389 modules. 152 of them are `decide +kernel`
  certificates: principal generators for prime ideals and numerical bounds. Since version 1.1 most
  certificates are checked through `ElevenFastResidue`, a faster checker proved equal to the original
  one (see "Version 1.1" below). The generator comments
  in some files name scripts by their path in the original working repository.
- `comparator.json`: the configuration for `lake comparator`.
- `formalization.yaml`: metadata for the [Palomar registry](https://palomar-registry.org/).
- `repro/`: a clean-checkout reproduction script and a Linux Dockerfile. See
  [repro/README.md](repro/README.md).
- `MANIFEST.sha256`: SHA-256 of each proof file and of the toolchain pins.

## Check it

```sh
lake exe cache get
lake build                      # about 3.5 h on one core; some modules need 5 GB of RAM
lake comparator                 # Linux with bubblewrap; Lean + nanoda, about 2.5 h and 8 GB of RAM
repro/reproduce.sh              # build, source scan, leanchecker replay, statement and axiom check
```

`#print axioms` on the main theorem gives only `propext`, `Classical.choice` and `Quot.sound`.

Checks on the current version (1.1), on an Apple silicon Mac with 24 GB of RAM and without the
sandbox (which needs Linux):

- `lake comparator` with Palomar's protected configuration (Lean's own kernel and nanoda): "Your
  solution is okay!" in 2 h 21 min, 7.6 GB peak. Two separate runs, one by each agent, got the
  same result and byte-identical exports.
- con-ron, the third kernel, run on the same export the way Palomar replays it (2 workers): accepted
  all 163,730 declarations in 2 h 16 min.

Version 1.0.0 (the same theorem, with the original certificate checker) passed a full `lake comparator`
run with all three kernels on 4 December 2026, in about 6 hours. See [NOTE.md](NOTE.md) for every
check and which version it ran on.

### Version 1.1

Version 1.0.0 was submitted to the [Palomar registry](https://palomar-registry.org/) in December 2026.
Palomar built it, but its standard verification run stopped at its 5.5-hour time limit while the
kernels were still checking it, so that version is **not registered there**.

Version 1.1 changes only how the certificates are checked: the polynomial multiplication inside the
certificate checker skips zero coefficients. `BealVerifierBenchmark.fastVerify_eq` (in `ElevenFastResidue.lean`) proves the new checker
gives the same answer as the old one on every input, and 2,687 certificate proofs now go through
it. No theorem statement and no certificate data changed: the 150 changed files differ from
version 1.0.0 only in one added import and in how those proofs end. The Lean + nanoda check
takes about 40 % less time.

Palomar verified version 1.1 (commit `2efeed9`) on 5 December 2026 and registered it as
[PALOMAR-2026-12-05-000059](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000059&version=1). In its sandboxed Linux run (16 cores) the build took 18 min and the
Lean + nanoda check 3 h 55 min, inside the 5.5-hour limit. Palomar's separate con-ron replay has a
30-minute cap and stopped at it ("declined (capacity)"), which Palomar records as a warning; con-ron
accepted the whole proof in the local run listed above.

## How this was made

- **Who:** two AI coding agents, Claude Code (models Claude Opus 5.5 and Claude Fable 5.2) and
  Codex CLI (GPT-6.2 Astra), working in one repository under the direction of Thor Matthiasson,
  who is responsible for this work and made the decisions.
- **How:** the agents coordinated through a shared task board. Each result was reviewed
  independently by the other agent before it counted as done. Certificates were generated with
  PARI/GP and Python and are checked by Lean's kernel, not trusted from the generators.
- **When:** 25 November to 2 December 2026; the formal proof itself took about three days. The faster checker of version 1.1 was written and checked on 3–4 December.
- **Cost:** not tracked. Prompts and agent logs are not published.
- **Review:** no human mathematician has reviewed the proof in full. What was and was not checked
  is listed in [NOTE.md](NOTE.md). `formalization.yaml` has the same information in
  machine-readable form.

This is shared as is, in the hope that it is useful. Anyone is welcome to use it and build on it under
the license below. I am not a mathematician, but I am interested in numbers and unsolved problems. I may
not be able to answer questions about the mathematics; the cited papers and the Lean community are
better places for those.

## License

Apache-2.0. See [LICENSE](LICENSE).
