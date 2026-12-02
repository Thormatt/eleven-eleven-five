# The residual case of x¹¹ + y¹¹ = z⁵ in Lean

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
lake comparator                 # Linux with bubblewrap; see the note on nanoda below
repro/reproduce.sh              # build, source scan, leanchecker replay, statement and axiom check
```

`#print axioms` on the main theorem gives only `propext`, `Classical.choice` and `Quot.sound`.

`lake comparator` also runs the nanoda kernel. With its default settings (4 worker threads, 8 MB
stack), nanoda alone took about 40 minutes and 7.3 GB of RAM on the whole proof (Apple silicon).
A full `lake comparator` run, with all its kernels, has not been completed on our machines.

## Authorship and AI use

The proofs were written by AI coding agents (Claude Code and Codex) under the direction of
Thor Matthiasson, who is responsible for this work. See `formalization.yaml` for details.

## License

Apache-2.0. See [LICENSE](LICENSE).
