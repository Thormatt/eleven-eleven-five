module

public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! # The two integer factors of a sum of eleventh powers -/

@[expose] public section

namespace Proofs.Beal

/-- The homogeneous eleventh cyclotomic cofactor of `a ^ 11 + b ^ 11`. -/
def elevenCofactor (a b : ℤ) : ℤ :=
  a ^ 10 - a ^ 9 * b + a ^ 8 * b ^ 2 - a ^ 7 * b ^ 3 + a ^ 6 * b ^ 4 -
    a ^ 5 * b ^ 5 + a ^ 4 * b ^ 6 - a ^ 3 * b ^ 7 + a ^ 2 * b ^ 8 -
    a * b ^ 9 + b ^ 10

theorem add_mul_elevenCofactor (a b : ℤ) :
    (a + b) * elevenCofactor a b = a ^ 11 + b ^ 11 := by
  unfold elevenCofactor
  ring

/-- Substitution of `-a` for `b` makes all eleven monomials equal to `a ^ 10`. -/
theorem elevenCofactor_modEq (a b : ℤ) :
    elevenCofactor a b ≡ 11 * a ^ 10 [ZMOD a + b] := by
  have hb : b ≡ -a [ZMOD a + b] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  calc
    elevenCofactor a b ≡ elevenCofactor a (-a) [ZMOD a + b] := by
      unfold elevenCofactor
      gcongr
    _ = 11 * a ^ 10 := by unfold elevenCofactor; ring

theorem isCoprime_add_elevenCofactor {a b : ℤ} (hab : Int.gcd a b = 1)
    (h11 : ¬ (11 : ℤ) ∣ a + b) : IsCoprime (a + b) (elevenCofactor a b) := by
  have ha : IsCoprime (a + b) a := by
    simpa only [mul_one] using
      (Int.isCoprime_iff_gcd_eq_one.mpr hab).symm.mul_add_left_left 1
  have hp : Prime (11 : ℤ) := by norm_num
  have hmul : IsCoprime (a + b) (11 * a ^ 10) :=
    (hp.coprime_iff_not_dvd.mpr h11).symm.mul_right ha.pow_right
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp (elevenCofactor_modEq a b).symm
  rw [hk]
  exact hmul.add_mul_left_right k

end Proofs.Beal
