module

public import Mathlib.Algebra.Ring.Int.Defs
public import Proofs.Beal.ElevenResidual

public section

/-!
# Proof of the residual case

Comparator checks that the theorem below has exactly the statement in `Challenge.lean` and uses
only `propext`, `Quot.sound` and `Classical.choice`. The proof development is `Proofs/Beal/`; its
last step is `Proofs.Beal.ElevenResidual.eleven_residual`.
-/

theorem ElevenElevenFive.residual_case (a b c : ℤ)
    (h : a * b * c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a ^ 11 + b ^ 11 = c ^ 5)
    (h10 : (10 : ℤ) ∣ a * b) : (11 : ℤ) ∣ a + b :=
  Proofs.Beal.ElevenResidual.eleven_residual a b c h h10
