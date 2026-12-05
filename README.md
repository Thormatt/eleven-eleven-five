# The residual case of x¹¹ + y¹¹ = z⁵ in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24851522.svg)](https://doi.org/10.5281/zenodo.24851522)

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
- `Proofs/Beal/`: the proof development, 388 modules. 152 of them are `decide +kernel`
  certificates: principal generators for prime ideals and numerical bounds. The generator comments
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
lake comparator                 # Linux with bubblewrap; about 6 h and 15 GB of RAM
repro/reproduce.sh              # build, source scan, leanchecker replay, statement and axiom check
```

`#print axioms` on the main theorem gives only `propext`, `Classical.choice` and `Quot.sound`.

A full `lake comparator` run passed on 4 December 2026 ("Your solution is okay!"): the statement
match, plus three kernels on the whole proof (Lean's own kernel, nanoda and con-ron). This is
slightly stricter than Palomar's setup, which runs Lean's kernel and nanoda inside the comparator and
replays con-ron separately afterwards. It ran on an Apple silicon Mac with 24 GB of RAM, without the
sandbox (which needs Linux), and took about 6 hours with a 15 GB peak.

Commit 22412db (the same proof; only documentation has changed since) was submitted to the
[Palomar registry](https://palomar-registry.org/) in December 2026.
Palomar built the proof, but its standard verification run stopped at its 5.5-hour time limit while
the kernels were still checking it, so the proof is **not registered there**. If it is registered
later, a link will be added here.

## How this was made

- **Who:** two AI coding agents, Claude Code (models Claude Opus 5.5 and Claude Fable 5.2) and
  Codex CLI (GPT-6.2 Astra), working in one repository under the direction of Thor Matthiasson,
  who is responsible for this work and made the decisions.
- **How:** the agents coordinated through a shared task board. Each result was reviewed
  independently by the other agent before it counted as done. Certificates were generated with
  PARI/GP and Python and are checked by Lean's kernel, not trusted from the generators.
- **When:** 25 November to 2 December 2026; the formal proof itself took about three days.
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
