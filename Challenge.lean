module

public import Mathlib.Algebra.Ring.Int.Defs

public section

/-!
# The residual case of x¹¹ + y¹¹ = z⁵

This is the statement a reader should audit. It uses only integer arithmetic, `Int.gcd` and
divisibility, with no definitions from the proof development.

Chen–Koutsianas (arXiv:2210.02316v2, Theorem 1.1) and Billerey–Chen–Dieulefait–Freitas
(arXiv:2205.15861v5, Theorem 1.5) together leave open exactly the primitive solutions with
10 ∣ ab and 11 ∤ a + b. The theorem below rules that class out. The signs of a, b, c are
arbitrary. See `repro/StatementCheck.lean` for the deduction of the full equation from the two
papers' statements, taken as hypotheses.
-/

/-- **The residual case of x¹¹ + y¹¹ = z⁵.** Let a, b, c be integers with abc ≠ 0,
gcd(a, b, c) = 1 and a¹¹ + b¹¹ = c⁵. If 10 divides ab, then 11 divides a + b. -/
theorem ElevenElevenFive.residual_case (a b c : ℤ)
    (h : a * b * c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a ^ 11 + b ^ 11 = c ^ 5)
    (h10 : (10 : ℤ) ∣ a * b) : (11 : ℤ) ∣ a + b := by
  sorry
