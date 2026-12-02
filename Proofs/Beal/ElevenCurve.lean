module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rational coordinates in the descent for signature (11, 11, 5)

If both the sum of the bases and the quadratic cyclotomic factor are fifth powers,
division by the square of the first fifth root gives a point on the descent curve.
For a sum of odd parity the ordinate is 2-adically integral.
-/

@[expose] public section

namespace Proofs.Beal

/-- Rational ordinate of the descent point attached to two integer bases. -/
def elevenOrdinate (a b : ℤ) : ℚ := ((a : ℚ) - b) / ((a : ℚ) + b)

/-- The identity taking the quadratic cyclotomic factor to the affine descent curve. -/
theorem elevenCurve_of_fifth_powers {K : Type*} [Field K] [CharZero K]
    {a b u : ℤ} {w t : K} (hs : a + b ≠ 0) (hu : a + b = u ^ 5)
    (hw : (a : K) ^ 2 + t * a * b + (b : K) ^ 2 = w ^ 5) :
    (2 - t) * ((elevenOrdinate a b : ℚ) : K) ^ 2 =
      4 * (w / (u : K) ^ 2) ^ 5 - (2 + t) := by
  have hsum : (a : K) + b ≠ 0 := by exact_mod_cast hs
  have hpow : (a : K) + b = (u : K) ^ 5 := by exact_mod_cast hu
  have hden : ((u : K) ^ 2) ^ 5 = ((a : K) + b) ^ 2 := by rw [hpow]; ring
  simp only [elevenOrdinate, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_intCast,
    div_pow, hden]
  field_simp [hsum]
  linear_combination 4 * hw

private theorem odd_den_fraction (m d : ℤ) (hd : ¬ (2 : ℤ) ∣ d) :
    ¬ 2 ∣ ((m : ℚ) / (d : ℚ)).den := by
  have hden := Rat.den_dvd m d
  rw [Rat.divInt_eq_div] at hden
  intro h
  exact hd ((show (2 : ℤ) ∣ (((m : ℚ) / (d : ℚ)).den : ℤ) by exact_mod_cast h).trans hden)

/-- An odd value of the sum gives an odd reduced denominator, including for negative sums. -/
theorem elevenOrdinate_den_odd {a b : ℤ} (hs : ¬ (2 : ℤ) ∣ a + b) :
    ¬ 2 ∣ (elevenOrdinate a b).den := by
  simpa [elevenOrdinate] using odd_den_fraction (a - b) (a + b) hs

/-- The two rational ordinates of the trivial points force a zero base. -/
theorem elevenOrdinate_endpoints {a b : ℤ} (hs : a + b ≠ 0)
    (hy : elevenOrdinate a b = 1 ∨ elevenOrdinate a b = -1) : a * b = 0 := by
  have hsum : (a : ℚ) + b ≠ 0 := by exact_mod_cast hs
  rcases hy with h | h
  · have heq := (div_eq_iff hsum).mp h
    have hb : (b : ℚ) = 0 := by linarith
    exact mul_eq_zero.mpr (Or.inr (by exact_mod_cast hb))
  · have heq := (div_eq_iff hsum).mp h
    have ha : (a : ℚ) = 0 := by linarith
    exact mul_eq_zero.mpr (Or.inl (by exact_mod_cast ha))

/-- A point classification restricted to 2-integral rational ordinates suffices for the descent. -/
theorem eleven_zero_of_curve_points {K : Type*} [Field K] [CharZero K]
    {a b u : ℤ} {t w : K} (hs : ¬ (2 : ℤ) ∣ a + b) (hu : a + b = u ^ 5)
    (hw : (a : K) ^ 2 + t * a * b + (b : K) ^ 2 = w ^ 5)
    (points : ∀ (x : K) (y : ℚ), ¬ 2 ∣ y.den →
      (2 - t) * (y : K) ^ 2 = 4 * x ^ 5 - (2 + t) → y = 1 ∨ y = -1) :
    a * b = 0 := by
  have hsum : a + b ≠ 0 := fun h => hs (h ▸ dvd_zero _)
  apply elevenOrdinate_endpoints hsum
  exact points _ _ (elevenOrdinate_den_odd hs) (elevenCurve_of_fifth_powers hsum hu hw)

/-- When the second base is even, the ordinate is of the form `1 + 4z` with `z`
2-integral. The Artin–Schreier coordinate in the disk at `(1,1)` is `W = 2z`. -/
theorem elevenOrdinate_even_right {a b : ℤ} (hs : ¬ (2 : ℤ) ∣ a + b) (hb : 2 ∣ b) :
    ∃ z : ℚ, ¬ 2 ∣ z.den ∧ elevenOrdinate a b = 1 + 4 * z := by
  obtain ⟨k, rfl⟩ := hb
  refine ⟨((-k : ℤ) : ℚ) / ((a + 2 * k : ℤ) : ℚ), odd_den_fraction _ _ hs, ?_⟩
  have hz : a + 2 * k ≠ 0 := fun h => hs (h ▸ dvd_zero _)
  have hden : (a : ℚ) + 2 * k ≠ 0 := by exact_mod_cast hz
  unfold elevenOrdinate
  push_cast
  field_simp [hden]
  ring

/-- Changing the ordinate to its negative exchanges the two integer bases. -/
theorem elevenOrdinate_swap (a b : ℤ) : elevenOrdinate b a = -elevenOrdinate a b := by
  simp only [elevenOrdinate, ← neg_div, neg_sub, add_comm (b : ℚ) a]

/-- With `y = 1 + 4z` and `W = 2z`, the affine equation is exactly the disk equation. -/
theorem elevenCurve_disk_iff {K : Type*} [Field K] [CharZero K] (x t z : K) :
    (2 - t) * (1 + 4 * z) ^ 2 = 4 * x ^ 5 - (2 + t) ↔
      (2 - t) * (2 * z) * (2 * z + 1) = x ^ 5 - 1 := by
  constructor
  · intro h
    linear_combination h / 4
  · intro h
    linear_combination 4 * h

/-- To exclude a primitive input it suffices to exclude nonzero `z` of odd denominator
in the disk `W = 2z`. The two alternatives for the even base account for both signs of `Y`. -/
theorem eleven_zero_of_disk_points {K : Type*} [Field K] [CharZero K]
    {a b u : ℤ} {t w : K} (hs : ¬ (2 : ℤ) ∣ a + b) (h₂ : (2 : ℤ) ∣ a * b)
    (hu : a + b = u ^ 5) (hw : (a : K) ^ 2 + t * a * b + (b : K) ^ 2 = w ^ 5)
    (disk : ∀ (x : K) (z : ℚ), ¬ 2 ∣ z.den →
      (2 - t) * (2 * (z : K)) * (2 * (z : K) + 1) = x ^ 5 - 1 → z = 0) :
    a * b = 0 := by
  have hsum : a + b ≠ 0 := fun h => hs (h ▸ dvd_zero _)
  have hc := elevenCurve_of_fifth_powers hsum hu hw
  have hpoint (y : ℚ)
      (hcurve : (2 - t) * (y : K) ^ 2 = 4 * (w / (u : K) ^ 2) ^ 5 - (2 + t))
      (hy : ∃ z : ℚ, ¬ 2 ∣ z.den ∧ y = 1 + 4 * z) : y = 1 := by
    obtain ⟨z, hz, rfl⟩ := hy
    push_cast at hcurve
    have hzero := disk _ z hz ((elevenCurve_disk_iff _ _ _).mp hcurve)
    simp [hzero]
  apply elevenOrdinate_endpoints hsum
  rcases Int.prime_two.dvd_mul.mp h₂ with ha | hb
  · have hy := elevenOrdinate_even_right (a := b) (b := a) (by simpa [add_comm] using hs) ha
    rw [elevenOrdinate_swap a b] at hy
    have hneg := hpoint (-elevenOrdinate a b) (by simpa using hc) hy
    exact Or.inr (by linarith)
  · exact Or.inl (hpoint _ hc (elevenOrdinate_even_right hs hb))

end Proofs.Beal
