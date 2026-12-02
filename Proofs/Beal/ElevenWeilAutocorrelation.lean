module

public import Proofs.Beal.ElevenWeilStrip
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The autocorrelation test in the Weil strip

The cosine transform uses angular frequency. Mathlib's Fourier frequency is
therefore divided by `2π`. The compact bump used for the 70,000 bound has
width `62/5`, so its autocorrelation has half-support `124/5`.
-/

open MeasureTheory Set Complex.HadamardThreeLines
open scoped FourierTransform Convolution ComplexConjugate

@[expose] public section

noncomputable section

namespace Proofs.Beal.ElevenWeilAutocorrelation

open ElevenWeilStrip

/-- Real autocorrelation with positive translation in the second factor. -/
def autocorrelation (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ y : ℝ, f y * f (y+s)

/-- The B15 bump before dilation. -/
def bump (x : ℝ) : ℝ := if x ∈ Icc (-1 : ℝ) 1 then Real.cos (Real.pi*x/2)^2 else 0

/-- B15 normalizes the unscaled autocorrelation by the reciprocal of 3/4. -/
def normalizedKernel (s : ℝ) : ℝ := (4/3) * autocorrelation bump s

/-- Dilation of the normalized B15 kernel. -/
def scaledKernel (B x : ℝ) : ℝ := normalizedKernel (x/B)

/-- The B15 width in logarithmic coordinates. -/
def b15Width : ℝ := 62/5

private theorem compact_of_vanish {E : Type*} [Zero E] {f : ℝ → E} {B : ℝ}
    (hf : ∀ x ∉ Icc (-B) B, f x = 0) : HasCompactSupport f := by
  exact HasCompactSupport.intro isCompact_Icc hf

theorem continuous_bump : Continuous bump := by
  apply continuous_if
  · intro x hx
    change x ∈ frontier (Icc (-1 : ℝ) 1) at hx
    rw [frontier_Icc (by norm_num : (-1:ℝ) ≤ 1)] at hx
    rcases hx with hx | hx
    · subst x
      simp [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    · have : x = 1 := hx
      subst x
      simp [Real.cos_pi_div_two]
  · fun_prop
  · fun_prop

private theorem autocorrelation_eq_convolution (f : ℝ → ℝ) :
    autocorrelation f = (fun t ↦ f (-t)) ⋆[ContinuousLinearMap.mul ℝ ℝ] f := by
  funext x
  simpa only [autocorrelation, convolution_mul, sub_eq_add_neg, add_comm x] using
    (integral_neg_eq_self (fun y : ℝ ↦ f y * f (y+x)) (μ := volume)).symm

theorem continuous_autocorrelation {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (autocorrelation f) := by
  rw [autocorrelation_eq_convolution]
  exact hc.continuous_convolution_right _ (hf.comp continuous_neg).locallyIntegrable hf

private theorem autocorrelation_even (f : ℝ → ℝ) (x : ℝ) :
    autocorrelation f (-x) = autocorrelation f x := by
  simpa [autocorrelation, mul_comm] using
    (integral_add_right_eq_self (fun y : ℝ ↦ f y * f (y+ -x)) x (μ := volume)).symm

private theorem autocorrelation_vanish {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x ∉ Icc (-B) B, f x = 0) : ∀ x ∉ Icc (-(2*B)) (2*B), autocorrelation f x = 0 := by
  intro x hx
  unfold autocorrelation
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : y ∈ Icc (-B) B
  · have hxy : y+x ∉ Icc (-B) B := by
      intro hxy
      exact hx ⟨by linarith [hy.2, hxy.1], by linarith [hy.1, hxy.2]⟩
    simp [hf _ hxy]
  · simp [hf _ hy]

private theorem ofReal_autocorrelation (f : ℝ → ℝ) :
    (fun x ↦ (autocorrelation f x : ℂ)) =
      (fun t ↦ (f (-t) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t ↦ (f t : ℂ)) := by
  funext x
  rw [autocorrelation, ← integral_complex_ofReal, convolution_mul]
  simpa only [Complex.ofReal_mul, sub_eq_add_neg, add_comm x] using
    (integral_neg_eq_self (fun y : ℝ ↦ (f y : ℂ) * (f (y+x) : ℂ)) (μ := volume)).symm

private theorem fourier_reflection (f : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun x ↦ (f (-x) : ℂ)) ξ = conj (𝓕 (fun x ↦ (f x : ℂ)) ξ) := by
  refine (congrFun (Real.fourierInv_eq_fourier_comp_neg (fun y : ℝ ↦ (f y : ℂ))).symm ξ).trans ?_
  rw [Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  have htwo : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp [smul_eq_mul, ← Complex.exp_conj, htwo]

private theorem fourier_autocorrelation {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    (𝓕 (fun x ↦ (autocorrelation f x : ℂ)) ξ).re = ‖𝓕 (fun x ↦ (f x : ℂ)) ξ‖^2 := by
  have hfC : Integrable (fun x : ℝ ↦ (f x : ℂ)) volume := hf.ofReal
  have hfN : Integrable (fun x : ℝ ↦ (f (-x) : ℂ)) volume := hfC.comp_neg
  rw [ofReal_autocorrelation, Real.fourier_mul_convolution_eq
    (f₁ := fun x : ℝ ↦ (f (-x) : ℂ)) (f₂ := fun x : ℝ ↦ (f x : ℂ))
    hfN hfC ξ,
    fourier_reflection, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem full_cosine_eq {g : ℝ → ℝ} {T : ℝ}
    (hg : ∀ x, g (-x) = g x) (hs : ∀ x ∉ Icc (-T) T, g x = 0) (t : ℝ) :
    cosineTransform g T t = ∫ x : ℝ, g x * Real.cos (t*x) := by
  let F := fun x : ℝ ↦ g x * Real.cos (t*x)
  have he (x : ℝ) : F |x| = F x := by
    rcases le_total 0 x with hx | hx
    · simp [abs_of_nonneg hx]
    · simp [F, abs_of_nonpos hx, hg, Real.cos_neg]
  have hr : (∫ x in Ioi (0:ℝ), F x) = ∫ x in Ioc 0 T, F x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := F) (s := Ioc 0 T)
      (t := Ioi (0:ℝ)) measurableSet_Ioi (fun x hx ↦ hx.1)
    intro x hx
    have hgt : T < x := lt_of_not_ge (fun h ↦ hx.2 ⟨hx.1, h⟩)
    simp [F, hs x (fun h ↦ (not_le_of_gt hgt) h.2)]
  calc
    cosineTransform g T t = 2 * ∫ x in Icc 0 T, F x := by
      rw [← integral_const_mul]
      simp only [cosineTransform, F, mul_assoc]
    _ = 2 * ∫ x in Ioi 0, F x := by rw [integral_Icc_eq_integral_Ioc, hr]
    _ = ∫ x : ℝ, F |x| := integral_comp_abs.symm
    _ = _ := by simp only [he, F]

private theorem fourier_re_eq_cosine {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ}
    (hs : ∀ x ∉ Icc (-T) T, g x = 0) (t : ℝ) :
    (𝓕 (fun x ↦ (g x : ℂ)) (t / (2 * Real.pi))).re = ∫ x : ℝ, g x * Real.cos (t*x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let F := fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * (t / (2 * Real.pi))) * Complex.I) • (g x : ℂ)
  have hc : HasCompactSupport F := compact_of_vanish (B := T) (fun x hx ↦ by simp [F, hs x hx])
  have hi : Integrable F := (show Continuous F by dsimp [F]; fun_prop).integrable_of_hasCompactSupport hc
  change RCLike.re (∫ x : ℝ, F x) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with x
  have ha : -2 * Real.pi * x * (t / (2 * Real.pi)) = -(t*x) := by
    field_simp [Real.pi_ne_zero]
  change (F x).re = _
  simp only [F, ha, smul_eq_mul]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, mul_comm]

/-- The half-interval cosine transform of a scaled real autocorrelation is a squared Fourier norm
times the original scale. -/
theorem cosineTransform_autocorrelation {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f)
    (hs : ∀ x ∉ Icc (-B) B, f x = 0) (c t : ℝ) :
    cosineTransform (fun x ↦ c * autocorrelation f x) (2*B) t =
      c * ‖𝓕 (fun x ↦ (f x : ℂ)) (t/(2*Real.pi))‖^2 := by
  have hc := compact_of_vanish hs
  have hA := autocorrelation_vanish hs
  have hbase : cosineTransform (autocorrelation f) (2*B) t =
      ‖𝓕 (fun x ↦ (f x : ℂ)) (t/(2*Real.pi))‖^2 :=
    (full_cosine_eq (autocorrelation_even f) hA t).trans <|
      (fourier_re_eq_cosine (continuous_autocorrelation hf hc) hA t).symm.trans <|
        fourier_autocorrelation (hf.integrable_of_hasCompactSupport hc) _
  rw [← hbase, cosineTransform, cosineTransform, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  ring

/-- Every nonnegative multiple of such an autocorrelation supplies B86's positive strip test. -/
theorem compactTransform_autocorrelation_re_nonneg {f : ℝ → ℝ} {B c : ℝ}
    (hf : Continuous f) (hs : ∀ x ∉ Icc (-B) B, f x = 0) (hc : 0 ≤ c)
    {s : ℂ} (hz : s ∈ verticalClosedStrip 0 1) :
    0 ≤ (compactTransform (fun x ↦ c * autocorrelation f x) (2*B) s).re := by
  apply compactTransform_re_nonneg (continuous_const.mul (continuous_autocorrelation hf (compact_of_vanish hs))) _ _ hz
  intro t
  change 0 ≤ cosineTransform (fun x ↦ c * autocorrelation f x) (2*B) t
  rw [cosineTransform_autocorrelation hf hs c t]
  positivity

/-- Scaling the argument multiplies the unnormalized autocorrelation of the scaled bump by `B`. -/
theorem scaledKernel_eq_autocorrelation {B : ℝ} (hB : 0 < B) (x : ℝ) :
    scaledKernel B x = (4/(3*B)) * autocorrelation (fun y ↦ bump (y/B)) x := by
  have hh := Measure.integral_comp_div (fun y ↦ bump y * bump (y + x/B)) B
  simp only [abs_of_pos hB, smul_eq_mul] at hh
  simp only [scaledKernel, normalizedKernel, autocorrelation, add_div]
  rw [hh, ← mul_assoc, show (4/(3*B))*B = (4/3 : ℝ) by field_simp]

private theorem scaled_bump_vanish {B : ℝ} (hB : 0 < B) (x : ℝ) (hx : x ∉ Icc (-B) B) :
    bump (x/B) = 0 := by
  have ho : x/B ∉ Icc (-1 : ℝ) 1 := by
    intro h
    apply hx
    exact ⟨by simpa only [neg_one_mul] using (le_div_iff₀ hB).mp h.1,
      by simpa only [one_mul] using (div_le_iff₀ hB).mp h.2⟩
  simp [bump, ho]

/-- Exact cosine transform of the normalized bump at any positive dilation. -/
theorem scaledKernel_cosineTransform {B : ℝ} (hB : 0 < B) (t : ℝ) :
    cosineTransform (scaledKernel B) (2*B) t =
      (4/(3*B)) * ‖𝓕 (fun x : ℝ ↦ (bump (x/B) : ℂ)) (t/(2*Real.pi))‖^2 := by
  rw [funext (scaledKernel_eq_autocorrelation hB)]
  exact cosineTransform_autocorrelation (continuous_bump.comp (continuous_id.div_const _))
    (scaled_bump_vanish hB) _ t

/-- B15's cosine-squared test at width 62/5 has nonnegative real part on the critical strip. -/
theorem b15_compactTransform_re_nonneg {s : ℂ} (hs : s ∈ verticalClosedStrip 0 1) :
    0 ≤ (compactTransform (scaledKernel b15Width) (2*b15Width) s).re := by
  have hB : 0 < b15Width := by norm_num [b15Width]
  rw [funext (scaledKernel_eq_autocorrelation hB)]
  exact compactTransform_autocorrelation_re_nonneg (continuous_bump.comp (continuous_id.div_const _))
    (scaled_bump_vanish hB) (by positivity) hs

end Proofs.Beal.ElevenWeilAutocorrelation
