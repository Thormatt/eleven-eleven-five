# A machine-checked proof of the residual case of x¹¹ + y¹¹ = z⁵

## 1. Result

**Theorem (Lean 4, `ElevenElevenFive.residual_case` in `Challenge.lean`; proved as `Proofs.Beal.ElevenResidual.eleven_residual`).** Let a, b, c be integers with
abc ≠ 0, gcd(a, b, c) = 1 and a¹¹ + b¹¹ = c⁵. If 10 ∣ ab, then 11 ∣ a + b.

```lean
theorem eleven_residual (a b c : ℤ)
    (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b
```

The proof is checked by the Lean kernel (Lean and Mathlib v4.36.0). `#print axioms` lists only
`propext`, `Classical.choice` and `Quot.sound`. The statement uses only integer arithmetic, gcd and
divisibility, with the standard Mathlib instances. So no definition internal to the development can
make it vacuous.

**Corollary (conditional).** Assume two results from the literature as hypotheses: Chen–Koutsianas
[CK, arXiv:2210.02316v2, Thm 1.1], specialised to n = 11, and Billerey–Chen–Dieulefait–Freitas
[BCDF, arXiv:2205.15861v5, Thm 1.5], specialised to n = 5. Then x¹¹ + y¹¹ = z⁵ has no non-trivial
primitive integer solution. The deduction is checked in Lean (`repro/StatementCheck.lean`):

- BCDF gives that a + b is odd, so 2 ∣ ab.
- CK then gives 5 ∣ ab, so 10 ∣ ab.
- The theorem gives 11 ∣ a + b, which BCDF excludes.

This is exactly the residual class that CK and BCDF leave open. Neither paper is formalized. We
compared their statements against the arXiv versions, not against the journal versions.

## 2. Credit and what is new

The method is Best–Dahmen–Freitas's for x¹³ + y¹³ = z⁵ [BDaF, §§3–5], moved to (11,11,5). We
derived this route on 25–26 November 2026 without knowing of Jaswal's preprint, which we found the
next day. **Jaswal, *The generalized Fermat equation x¹¹ + y¹¹ = z⁵* (preprint, 4 October 2026),
Remark 7.12**, had already sketched the same argument, so the sketch has priority:
- a descent to a genus-two curve over Q(ζ₁₁)⁺;
- a degree-25 field L whose class number is shown to be 1 (by a Belabas–Diaz y Diaz–Friedman bound
  together with principality of primes up to norm about 4·10⁶);
- a Chabauty-type finish.

Jaswal's main proof of the full equation (Theorem C) takes a different route.

Our L is Jaswal's field. Let k = Q(ζ₁₁)⁺ and t = ζ₁₁ + ζ₁₁⁻¹. Our L is k(b) with b⁵ = d ∈ k, and
s = b⁻². Two generator identities are checked in Lean: s⁵ = (2 + t)/4 and d·s² = b. So k(b) = k(s),
and k(s) is the field k(((2 + t)/4)^{1/5}) of Remark 7.12. It has degree 5 over k, so every choice of
the fifth root gives the same field up to k-isomorphism.

What this work adds:
1. **A complete machine-checked proof** of the residual case, along that route.
2. **Odd class number suffices.** The descent only needs h(L) to be odd, not h(L) = 1. That shrinks
   the principality certificate to prime ideals of norm ≤ 150,000. The result is unconditional: no
   GRH is assumed. No Belabas–Diaz y Diaz–Friedman estimate is imported either. We follow their
   explicit-formula approach, but the signed bound for this particular field is proved in Lean.

## 3. Outline of the formal proof

1. **Descent.** The proof first reduces a primitive solution with 10 ∣ ab and 11 ∤ a + b to a
   fifth-power condition over k = Q(ζ₁₁)⁺. It uses:
   - the factorisation of a¹¹ + b¹¹;
   - the class number of k being 1;
   - a sieve over the 625 unit classes modulo fifth powers.

   This produces a point on the genus-two curve in a disk. The point's x-coordinate lies in the real
   quintic field k, and its ordinate z is rational with odd denominator. A local "halving" obstruction,
   built from 22 local character columns, rules that point out *provided h(L) is odd*
   (`ElevenChartResidual.eleven_residual_of_odd`).
2. **Odd class number, in two parts.**
   - **(a) Principality.** Every prime ideal of L with norm ≤ 150,000 is principal. Explicit
     generators are checked in 152 batch modules (`ElevenArchiveBound` to 70,000,
     `ElevenPrimeExtension` to 150,000).
   - **(b) Detection.** Every non-trivial quadratic class character of L is −1 on some prime of
     norm ≤ 150,000 (`detectsSigns_of_characterGap`). This comes from the Weil explicit formula for
     the Hecke L-function of the character, with a compactly supported test function of width
     62/5 whose zero contribution is non-negative throughout the critical strip
     (`ElevenWeilProved.b15_weil`). Primes up to X = 58,952,625,459 enter the sum.

   By (a), every such character is +1 on those primes. So no non-trivial quadratic character
   exists, and h(L) is odd.
3. **Numerics, all inside Lean.** Detection reduces to the explicit inequality
   log|d_L| < A + H − T:
   - log|d_L| ≤ 102.057;
   - the archimedean term A ≥ 81.343;
   - H ≥ 24.262 is a certified lower bound for the prime sum up to 150,000. It uses 13,915 tagged
     degree-one primes, kept as an exact count in 379 bins, together with the primes above 2
     and 11.
   - T bounds the signed remainder. Between 150,000 and 4·10⁶ it uses exact per-prime certificates
     over 385 intervals. Beyond 4·10⁶ it uses a periodic wheel bound.

   The certified margin is about 0.19 (`ElevenB15Gap.characterGap`). As a consistency check, PARI
   (GRH-conditional) gives h(L) = 1 and log|d_L| = 102.0568.

## 4. Verification status

| Check | Status |
|---|---|
| Kernel build, standard axioms only, on the final theorem and its main inputs | done (macOS) |
| Source scan of the import closure (388 modules; 389 in version 1.1, scanned again): no `sorry`, axiom, `opaque`, `unsafe`, `extern`, `native_decide`, kernel bypass | done |
| `leanchecker` replay of every module of the closure, one at a time | done (macOS) |
| Negative control: `leanchecker` rejects a kernel-bypassed proof of False (which `#print axioms` misses) | done |
| Cross-review of every component by two AI agents (see "Authorship") | done |
| Clean-clone build, `leanchecker` replay of the 388-module closure, and statement check on Linux (`repro/reproduce.sh`, Docker aarch64; generated C files deleted mid-run for disk space) | done |
| Second, independent kernel: nanoda on the whole proof (one export of the main theorem and all its dependencies), configured as `lake comparator` runs it (4 worker threads, default 8 MB stack) | done: 166,254 declarations, zero typechecker errors and one pretty-printer diagnostic (41 min, 7.3 GB) |
| The same, single-threaded with a 64 MB stack, on the earlier version of two certificate modules (see below) | done: 166,249 declarations, zero typechecker errors and one pretty-printer diagnostic (2.0 h, 3.6 GB) |
| Full `lake comparator` run (Challenge/Solution statement match; Lean, nanoda and con-ron kernels on the whole proof, all three inside the comparator, whereas Palomar replays con-ron separately) | done (macOS, without the Linux sandbox): "Your solution is okay!"; con-ron accepted 163,704 declarations; 6.1 h, 15 GB peak. Two earlier attempts on the same machine had been stopped for lack of free memory |
| Palomar registry verification of version 1.0.0 (December 2026) | **not completed**: the build passed (29 min, 16 cores); the kernel check was stopped at the standard 5.5-hour limit |
| Version 1.1: `lake comparator` with Palomar's protected configuration (Lean and nanoda), on the version 1.1 files (they match this `MANIFEST.sha256`) | done twice, independently by each agent (macOS, without the Linux sandbox): "Your solution is okay!", 2 h 21 min, 7.6 GB peak; the two solution exports are byte-identical |
| Version 1.1: con-ron on that export, as Palomar replays it (2 workers, verified mode) | done: accepted 163,730 declarations, 2 h 16 min, 10.3 GB |
| Version 1.1: Palomar registry verification (commit `2efeed9`, 5 December 2026) | **passed and registered** as [PALOMAR-2026-12-05-000059](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000059&version=1): "nanoda kernel accepts the solution", "Lean default kernel accepts the solution" in Palomar's sandboxed Linux run; build 18 min, Lean + nanoda 3 h 55 min. The separate con-ron replay stopped at its 30-minute cap (recorded as a warning, "declined (capacity)") |
| Mathlib declarations the proof uses, rechecked by Lean's kernel | done as part of the `lake comparator` run above, which checks the exported theorem with all its dependencies (nanoda did the same earlier). The rest of Mathlib was not replayed |
| CK and BCDF: comparison with the journal versions | **not done** |

The two certificate modules `ElevenArchiveBatches/Range1000` and `ElevenPrimeBatch100` were changed
after most of these checks: a record whose groups were checked by case analysis on the group index
now uses a general lemma, `checkRecord_two` or `checkRecord_of`. The old proofs made nanoda's worker
threads overflow their 8 MB stack. Only private proofs changed, plus the new private lemmas and one private
definition (`GroupsOk`); no public statement or definition did. The
changed modules were rebuilt, replayed with `leanchecker`, and checked again by nanoda as part of the
whole proof (first row above). The Linux clean-clone run and the full `leanchecker` replay were done on
the earlier version.

### Version 1.1

Version 1.1 adds one module, `ElevenFastResidue`, with a polynomial multiplication that skips zero
coefficients, and the theorem `BealVerifierBenchmark.fastVerify_eq`: the new certificate checker returns the
same boolean as the original `verify` on every input. In 150 certificate modules, 2,687 proofs of the form
`verify … = true := by decide +kernel` now first apply `verified_of_fast` and then run `decide +kernel` on the
faster checker. The other 93 certificate proofs (hand-split computations) are unchanged. A line-by-line
comparison with version 1.0.0 shows no other change: every statement and every certificate datum is the same.
The Linux clean-clone run and the per-module `leanchecker` replay in the table were done on earlier versions;
for version 1.1 the whole proof was checked by the comparator and con-ron as listed.

## 5. Reproduce

```sh
repro/reproduce.sh      # see repro/README.md; exits 0 only if every step passes
```

Pinned versions: `lean-toolchain` (v4.36.0), `lake-manifest.json` (Mathlib v4.36.0).
`MANIFEST.sha256` lists the SHA-256 of every proof file.

## Authorship

The Lean proofs, the certificate generators and the numerical bounds were written by AI coding agents
(Claude Code and Codex) under the direction of Thor Matthiasson, who is responsible for this work. Each
agent independently reviewed the other's results. There has been no human mathematical review yet.

## What we do not claim

- The Beal conjecture is not solved. This is one exponent triple.
- The full (11,11,5) equation is proved in Lean only *conditionally* on CK and BCDF.
- This is not a first proof of (11,11,5), nor a new route. Jaswal's preprint (not yet refereed)
  claims the full equation, and its Remark 7.12 sketched this route before we derived it
  independently.

## References

- [CK] I. Chen, A. Koutsianas, *A modular approach to Fermat equations of signature (p,p,5) using
  Frey hyperelliptic curves*, arXiv:2210.02316v2 (reported forthcoming).
- [BCDF] N. Billerey, I. Chen, L. Dieulefait, N. Freitas, *On Darmon's program for the generalized
  Fermat equation, I*, arXiv:2205.15861v5.
- [BDaF] A. J. Best, S. R. Dahmen, N. Freitas, *On the generalized Fermat equation
  x¹³ + y¹³ = zⁿ*, arXiv:2510.12092.
- [J] M. Jaswal, *The generalized Fermat equation x¹¹ + y¹¹ = z⁵*, preprint, October 2026,
  doi:10.5281/zenodo.23149241. See Remark 7.12.
