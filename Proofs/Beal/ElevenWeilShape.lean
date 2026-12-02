module

public import Proofs.Beal.ElevenWeilKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Shape of the compact autocorrelation kernel -/

@[expose] public section

open MeasureTheory Real Set

namespace Proofs.Beal.ElevenWeilShape

open ElevenWeilAutocorrelation ElevenWeilKernel

/-- The integrand defining the autocorrelation is nonnegative for every translation. -/
theorem normalizedKernel_nonneg (s : ℝ) : 0 ≤ normalizedKernel s := by
  have hb (y : ℝ) : 0 ≤ bump y := by unfold bump; split <;> positivity
  exact mul_nonneg (by norm_num : 0 ≤ (4/3 : ℝ)) (integral_nonneg fun y => mul_nonneg (hb y) (hb (y+s)))

private theorem mul_cos_le_sin {u : ℝ} (hu : 0 ≤ u) (huπ : u ≤ π) :
    u * cos u ≤ sin u := by
  have hd (x : ℝ) : HasDerivAt (fun t => sin t - t * cos t) (x * sin x) x := by
    convert (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x)) using 1
    ring
  have hm : MonotoneOn (fun t => sin t - t * cos t) (Icc 0 π) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
      (fun x _ => (hd x).hasDerivWithinAt) fun x hx => by
        obtain ⟨h0, hπ⟩ := interior_subset hx
        exact mul_nonneg h0 (sin_nonneg_of_nonneg_of_le_pi h0 hπ)
  have h := hm (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩) ⟨hu, huπ⟩ hu
  simpa using h

private noncomputable def slope (s : ℝ) : ℝ :=
  (2 * (cos (π*s) - 1) - ((2-s)*π) * sin (π*s)) / 6

private theorem closedForm_derivative (s : ℝ) : HasDerivAt closedForm (slope s) s := by
  have h := (hasDerivAt_id' s).const_mul π
  have hd := ((((hasDerivAt_id' s).const_sub 2).mul (h.cos.const_add 2)).div_const 6).add
    (h.sin.div_const (2*π))
  convert hd using 1
  · rfl
  · unfold slope
    field_simp [Real.pi_ne_zero]
    ring

private theorem slope_nonpos {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) : slope s ≤ 0 := by
  let u := π * (2-s)/2
  have hu : 0 ≤ u := div_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hs2)) (by norm_num)
  have huπ : u ≤ π := by dsimp [u]; nlinarith [mul_nonneg pi_pos.le hs]
  have hsincos := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hu huπ)
    (sub_nonneg.mpr (mul_cos_le_sin hu huπ))
  have angle : π*s = 2*π - 2*u := by dsimp [u]; ring
  have span : (2-s)*π = 2*u := by dsimp [u]; ring
  rw [slope, angle, cos_two_pi_sub, sin_two_pi_sub, span, cos_two_mul, sin_two_mul]
  nlinarith [sin_sq_add_cos_sq u]

/-- The autocorrelation decreases throughout the nonnegative half-line. -/
theorem normalizedKernel_antitoneOn : AntitoneOn normalizedKernel (Ici 0) := by
  have hc : AntitoneOn closedForm (Icc 0 2) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (by unfold closedForm; fun_prop)
      (fun x _ => (closedForm_derivative x).hasDerivWithinAt) fun x hx =>
        slope_nonpos (interior_subset hx).1 (interior_subset hx).2
  intro s hs t ht hst
  by_cases ht2 : t ≤ 2
  · rw [normalizedKernel_eq_closedForm hs (hst.trans ht2), normalizedKernel_eq_closedForm ht ht2]
    exact hc ⟨hs, hst.trans ht2⟩ ⟨ht, ht2⟩ hst
  · rw [normalizedKernel_of_two_lt (lt_of_not_ge ht2)]
    exact normalizedKernel_nonneg s

/-- On the support the cubic errors of the sine and cosine bounds cancel in the closed formula. -/
theorem one_sub_normalizedKernel_le {s : ℝ} (hs : 0 ≤ s) :
    1 - normalizedKernel s ≤ π^2*s^2/6 := by
  by_cases hs2 : s ≤ 2
  · rw [normalizedKernel_eq_closedForm hs hs2]
    have hc := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := π*s)) (sub_nonneg.mpr hs2)
    have ht := div_le_div_of_nonneg_right (sin_ge_sub_cube (mul_nonneg pi_pos.le hs))
      (show 0 ≤ 2*π by positivity)
    have h : 1 - π^2*s^2/6 ≤ closedForm s := calc
      _ = (2-s) * (2 + (1-(π*s)^2/2))/6 + (π*s - (π*s)^3/6)/(2*π) := by
        field_simp [Real.pi_ne_zero]
        ring
      _ ≤ _ := by unfold closedForm; linarith
    linarith
  · rw [normalizedKernel_of_two_lt (lt_of_not_ge hs2)]
    have h := mul_le_mul Real.two_le_pi (le_of_lt (lt_of_not_ge hs2)) (by norm_num) pi_pos.le
    nlinarith [sq_nonneg (π*s-4)]

/-- The pointwise error estimate with the dilation used in the archimedean integrals. -/
theorem scaledKernel_loss {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    0 ≤ 1 - scaledKernel B x ∧ 1 - scaledKernel B x ≤ π^2/(6*B^2)*x^2 := by
  have h := div_nonneg hx hB.le
  have hle := normalizedKernel_antitoneOn (show 0 ∈ Ici (0:ℝ) by simp) h h
  rw [normalizedKernel_zero] at hle
  refine ⟨sub_nonneg.mpr hle, (one_sub_normalizedKernel_le h).trans_eq ?_⟩
  ring

end Proofs.Beal.ElevenWeilShape
