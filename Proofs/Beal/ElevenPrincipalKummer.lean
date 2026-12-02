module

public import Proofs.Beal.ElevenAffineNorm
public import Proofs.Beal.ElevenAffineRing
import Mathlib.Tactic.NormNum

/-! # Signed evaluation of a principal norm at the branch point

For a quintic model `y² = x⁵ − c`, the norm of `a + by` evaluates to `a(θ)²` at
any root `θ` of the branch polynomial. The sign from the degree cancels the sign
of the dominant term of the norm, so the normalized value is still a square.
-/

@[expose] public section

namespace Proofs.Beal.ElevenPrincipalKummer

open Polynomial ElevenAffineRing

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {c : k}

/-- Evaluate the monic associate of `p` at `θ`, with its sign at infinity. -/
noncomputable def normalizedValue (θ : L) (p : k[X]) : L :=
  (-1 : L) ^ p.natDegree * aeval θ p / algebraMap k L p.leadingCoeff

theorem normalizedValue_mul (θ : L) (p q : k[X]) :
    normalizedValue θ (p * q) = normalizedValue θ p * normalizedValue θ q := by
  by_cases hp : p = 0
  · simp [hp, normalizedValue]
  by_cases hq : q = 0
  · simp [hq, normalizedValue]
  simp only [normalizedValue, natDegree_mul hp hq, pow_add, map_mul, leadingCoeff_mul,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- Multiplying a polynomial generator by a nonzero constant preserves its value. -/
theorem normalizedValue_C_mul (θ : L) {u : k} (hu : u ≠ 0) (p : k[X]) :
    normalizedValue θ (C u * p) = normalizedValue θ p := by
  rw [normalizedValue_mul]
  simp [normalizedValue, hu]

/-- Evaluation of a principal norm at a root of the branch polynomial. -/
theorem aeval_norm (θ : L) (hθ : θ ^ 5 = algebraMap k L c) (z : CoordinateRing c) :
    aeval θ z.norm = (aeval θ z.re) ^ 2 := by
  simp [ElevenAffineNorm.norm_formula, hθ]

/-- The leading coefficient of the norm is its degree sign times a square in the base field. -/
theorem leadingCoeff_norm_signed_square (z : CoordinateRing c) :
    ∃ l : k, z.norm.leadingCoeff = (-1 : k) ^ z.norm.natDegree * l ^ 2 := by
  by_cases hi : z.im = 0
  · refine ⟨z.re.leadingCoeff, ?_⟩
    rw [ElevenAffineNorm.natDegree_norm_of_im_eq_zero z hi, ElevenAffineNorm.norm_formula, hi]
    simp [leadingCoeff_pow, pow_mul]
  · have hF : (X ^ 5 - C c : k[X]) ≠ 0 := by
      intro h
      have he := natDegree_X_pow_sub_C (n := 5) c
      rw [h, natDegree_zero] at he
      contradiction
    have hb : ((X ^ 5 - C c)*z.im ^ 2).natDegree = 5 + 2*z.im.natDegree := by
      rw [natDegree_mul hF (pow_ne_zero _ hi), natDegree_X_pow_sub_C, natDegree_pow]
    have ha : (z.re ^ 2).natDegree = 2*z.re.natDegree := natDegree_pow ..
    have hn := ElevenAffineNorm.natDegree_norm_of_im_ne_zero z hi
    rcases lt_or_gt_of_ne (show (z.re ^ 2).natDegree ≠ ((X ^ 5 - C c)*z.im ^ 2).natDegree by omega) with h | h
    · refine ⟨z.im.leadingCoeff, ?_⟩
      rw [hn, max_eq_right (by omega), ElevenAffineNorm.norm_formula,
        leadingCoeff_sub_of_degree_lt' (degree_lt_degree h), leadingCoeff_mul,
        leadingCoeff_X_pow_sub_C (by decide : 0 < 5), leadingCoeff_pow]
      norm_num [pow_add, pow_mul]
    · refine ⟨z.re.leadingCoeff, ?_⟩
      rw [hn, max_eq_left (by omega), ElevenAffineNorm.norm_formula,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree h), leadingCoeff_pow]
      simp [pow_mul]

/-- The signed normalized value of a principal norm is square, over any field extension
containing a root of the branch polynomial. -/
theorem normalizedValue_norm_isSquare (θ : L) (hθ : θ ^ 5 = algebraMap k L c) (z : CoordinateRing c) :
    IsSquare (normalizedValue θ z.norm) := by
  obtain ⟨l, hl⟩ := leadingCoeff_norm_signed_square z
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨aeval θ z.re / algebraMap k L l, ?_⟩
  rw [normalizedValue, aeval_norm θ hθ, hl, map_mul, map_pow, map_pow, map_neg, map_one,
    mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), div_pow]

/-- Nonzero evaluation of the real component guarantees a nonzero normalized value. -/
theorem normalizedValue_norm_ne_zero (θ : L) (hθ : θ ^ 5 = algebraMap k L c) (z : CoordinateRing c)
    (hr : aeval θ z.re ≠ 0) : normalizedValue θ z.norm ≠ 0 := by
  have hn : z.norm ≠ 0 := fun h => hr (by simpa [h] using (aeval_norm θ hθ z).symm)
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ((aeval_norm θ hθ z).symm ▸ pow_ne_zero 2 hr))
    ((map_ne_zero (algebraMap k L)).mpr (leadingCoeff_ne_zero.mpr hn))

/-- At the concrete branch field, every principal norm away from the branch ideal
has nonzero square value. -/
theorem eleven_normalized_principal_norm (z : CoordinateRing elevenCurveConstant)
    (hz : z ∉ branchIdeal elevenCurveConstant) :
    normalizedValue elevenSelmerTheta z.norm ≠ 0 ∧ IsSquare (normalizedValue elevenSelmerTheta z.norm) := by
  apply And.intro _ (normalizedValue_norm_isSquare elevenSelmerTheta elevenSelmerTheta_pow z)
  apply normalizedValue_norm_ne_zero elevenSelmerTheta elevenSelmerTheta_pow z
  intro h
  apply hz
  rwa [← elevenBranchReduction_ker, RingHom.mem_ker, elevenBranchReduction_apply]

end Proofs.Beal.ElevenPrincipalKummer
