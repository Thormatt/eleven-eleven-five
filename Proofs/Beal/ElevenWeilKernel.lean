module

public import Proofs.Beal.ElevenWeilAutocorrelation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Closed form for the cosine-squared autocorrelation used in the prime weights -/

@[expose] public section

open MeasureTheory Real Set

namespace Proofs.Beal.ElevenWeilKernel

/-- The normalized overlap on the positive half of the support. -/
noncomputable def closedForm (s : ℝ) : ℝ :=
  (2 - s) * (2 + cos (π * s)) / 6 + sin (π * s) / (2 * π)

private theorem product_expansion (a c : ℝ) :
    cos (a / 2) ^ 2 * cos ((a + c) / 2) ^ 2 =
      (2 + cos c) / 8 + cos a / 4 + cos (a + c) / 4 + cos (2 * a + c) / 8 := by
  rw [Real.cos_sq, Real.cos_sq, show 2 * (a / 2) = a by ring,
    show 2 * ((a + c) / 2) = a + c by ring]
  have h := Real.two_mul_cos_mul_cos a (a + c)
  rw [show a - (a + c) = -c by ring, Real.cos_neg,
    show a + (a + c) = 2 * a + c by ring] at h
  nlinarith

private noncomputable def primitive (s y : ℝ) : ℝ :=
  ((2 + cos (π * s)) / 8) * y + sin (π * y) / (4 * π) +
    sin (π * y + π * s) / (4 * π) + sin (2 * π * y + π * s) / (16 * π)

private theorem primitive_derivative (s y : ℝ) :
    HasDerivAt (primitive s)
      (cos (π * y / 2) ^ 2 * cos (π * (y + s) / 2) ^ 2) y := by
  have hy := (hasDerivAt_id' y).const_mul π
  have h₂y := (hasDerivAt_id' y).const_mul (2 * π)
  have hlinear := (hasDerivAt_id' y).const_mul ((2 + cos (π * s)) / 8)
  have h₁ := hy.sin.div_const (4 * π)
  have h₂ := (hy.add_const (π * s)).sin.div_const (4 * π)
  have h₃ := (h₂y.add_const (π * s)).sin.div_const (16 * π)
  have hd := ((hlinear.add h₁).add h₂).add h₃
  change HasDerivAt (primitive s) _ y at hd
  convert hd using 1
  rw [show π * (y + s) / 2 = (π * y + π * s) / 2 by ring, product_expansion]
  rw [show 2 * (π * y) + π * s = 2 * π * y + π * s by ring]
  field_simp [Real.pi_ne_zero]
  ring

/-- Integrating over the overlap of the two translated support intervals yields the
closed expression used by the numerical certificate. -/
theorem normalized_overlap_eq_closedForm {s : ℝ} (hs2 : s ≤ 2) :
    (4 / 3 : ℝ) * (∫ y in Icc (-1 : ℝ) (1 - s),
      cos (π * y / 2) ^ 2 * cos (π * (y + s) / 2) ^ 2) = closedForm s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 - s by linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => primitive_derivative s y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold primitive closedForm
  rw [show π * (1 - s) = π - π * s by ring,
    show π - π * s + π * s = π by ring,
    show 2 * π * (1 - s) + π * s = -(π * s - 2 * π) by ring,
    show π * (-1) + π * s = π * s - π by ring,
    show 2 * π * (-1) + π * s = π * s - 2 * π by ring]
  simp only [mul_neg_one, sin_neg, sin_pi, sin_pi_sub, sin_sub_pi, sin_sub_two_pi]
  field_simp [Real.pi_ne_zero]
  ring

open ElevenWeilAutocorrelation

private theorem bump_product_eq_indicator {s : ℝ} (hs : 0 ≤ s) :
    (fun y => bump y * bump (y + s)) =
      (Icc (-1 : ℝ) (1 - s)).indicator
        (fun y => cos (π * y / 2) ^ 2 * cos (π * (y + s) / 2) ^ 2) := by
  funext y
  by_cases hy : y ∈ Icc (-1 : ℝ) (1 - s)
  · have hy₁ : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    have hy₂ : y + s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp [bump, hy, hy₁, hy₂]
  · rw [indicator_of_notMem hy]
    by_cases hy₁ : y ∈ Icc (-1 : ℝ) 1
    · have hy₂ : y + s ∉ Icc (-1 : ℝ) 1 := fun h => hy ⟨hy₁.1, by linarith [h.2]⟩
      simp [bump, hy₂]
    · simp [bump, hy₁]

/-- The integral used to prove strip positivity is exactly the closed expression
evaluated in the numerical certificate. -/
theorem normalizedKernel_eq_closedForm {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    normalizedKernel s = closedForm s := by
  unfold normalizedKernel autocorrelation
  rw [bump_product_eq_indicator hs, integral_indicator measurableSet_Icc]
  exact normalized_overlap_eq_closedForm hs2

theorem normalizedKernel_zero : normalizedKernel 0 = 1 := by
  rw [normalizedKernel_eq_closedForm (by norm_num) (by norm_num)]
  norm_num [closedForm]

/-- On the nonnegative half-line beyond the support the two bumps have disjoint interiors. -/
theorem normalizedKernel_of_two_lt {s : ℝ} (hs : 2 < s) : normalizedKernel s = 0 := by
  unfold normalizedKernel autocorrelation
  rw [bump_product_eq_indicator (by linarith : 0 ≤ s), integral_indicator measurableSet_Icc,
    Set.Icc_eq_empty_of_lt (by linarith : 1 - s < -1)]
  simp

theorem scaledKernel_eq_closedForm {B x : ℝ} (hB : 0 < B)
    (hx : 0 ≤ x) (hx2 : x ≤ 2 * B) :
    scaledKernel B x = closedForm (x / B) :=
  normalizedKernel_eq_closedForm (div_nonneg hx hB.le) ((div_le_iff₀ hB).mpr hx2)

end Proofs.Beal.ElevenWeilKernel
