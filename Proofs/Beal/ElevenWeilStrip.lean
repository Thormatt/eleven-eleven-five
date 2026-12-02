module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the symmetric compact test transform on the critical strip

The half-interval formula incorporates the even extension of a real test on
`[0,T]`. Its real part on either boundary is the cosine transform at angular
frequency `s.im`.
-/

open Complex.HadamardThreeLines MeasureTheory Set

@[expose] public section

noncomputable section

namespace Proofs.Beal.ElevenWeilStrip

/-- Three lines applied to the exponential of the negative of a bounded holomorphic function. -/
theorem re_nonneg_on_strip {Φ : ℂ → ℂ}
    (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1))
    (hbound : ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖Φ z‖ ≤ M)
    (hzero : ∀ z : ℂ, z.re = 0 → 0 ≤ (Φ z).re)
    (hone : ∀ z : ℂ, z.re = 1 → 0 ≤ (Φ z).re)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) : 0 ≤ (Φ z).re := by
  let G : ℂ → ℂ := fun w ↦ Complex.exp (-Φ w)
  have hG : DiffContOnCl ℂ G (verticalStrip 0 1) :=
    Complex.differentiable_exp.comp_diffContOnCl hΦ.neg
  obtain ⟨M, hM⟩ := hbound
  have hGB : BddAbove ((norm ∘ G) '' verticalClosedStrip 0 1) := by
    refine ⟨Real.exp M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    change ‖Complex.exp (-Φ w)‖ ≤ Real.exp M
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
    exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (hM w hw)
  have hnorm (w : ℂ) : ‖G w‖ ≤ 1 ↔ 0 ≤ (Φ w).re := by
    simp [G, Complex.norm_exp, Real.exp_le_one_iff]
  apply (hnorm z).mp
  simpa using norm_le_interp_of_mem_verticalClosedStrip₀₁' G (a := 1) (b := 1) hz hG hGB
    (fun w hw ↦ (hnorm w).mpr (hzero w hw)) (fun w hw ↦ (hnorm w).mpr (hone w hw))

/-- The symmetrized exponential kernel, including the test weight. -/
def kernel (h : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  ((2 * h x / Real.cosh (x / 2) : ℝ) : ℂ) * Complex.cosh ((s - ((1/2 : ℝ) : ℂ)) * x)

/-- Symmetric transform of the test on the compact half-interval. -/
def compactTransform (h : ℝ → ℝ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Icc 0 T, kernel h s x

/-- Real cosine transform in angular frequency, with the even-extension factor. -/
def cosineTransform (h : ℝ → ℝ) (T t : ℝ) : ℝ :=
  ∫ x in Icc 0 T, 2 * h x * Real.cos (t * x)

private theorem continuous_kernel {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (kernel h).uncurry := by
  unfold Function.uncurry kernel
  fun_prop (disch := intros; positivity)

private theorem kernel_derivative (h : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    HasDerivAt (fun w ↦ kernel h w x)
      (((2 * h x / Real.cosh (x / 2) : ℝ) : ℂ) *
        (Complex.sinh ((s - ((1/2 : ℝ) : ℂ)) * x) * x)) s := by
  unfold kernel
  have hd := (((hasDerivAt_id s).sub_const ((1/2 : ℝ) : ℂ)).mul_const (x : ℂ)).ccosh
  simpa using hd.const_mul ((2 * h x / Real.cosh (x / 2) : ℝ) : ℂ)

/-- Continuity of the real test suffices for entire dependence on the strip variable. -/
theorem compactTransform_differentiable {h : ℝ → ℝ} (hh : Continuous h) (T : ℝ) :
    Differentiable ℂ (compactTransform h T) := by
  intro s
  apply HasFDerivAt.differentiableAt
  apply hasFDerivAt_integral_of_continuousOn_fderiv (F := kernel h) (u := univ)
    (k := Icc 0 T) Filter.univ_mem isCompact_Icc measurableSet_Icc
    isCompact_Icc.measure_lt_top.ne subset_rfl (continuous_kernel hh).continuousOn
  · intro x _ w _
    exact (kernel_derivative h w x).differentiableAt.differentiableWithinAt
  · simp_rw [(kernel_derivative h _ _).hasFDerivAt.fderiv]
    apply Continuous.continuousOn
    apply (ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1).continuous.comp
    fun_prop (disch := intros; positivity)

private theorem norm_cosh_le (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div]
  simpa [Complex.norm_exp] using
    (div_le_div_of_nonneg_right (norm_add_le (Complex.exp z) (Complex.exp (-z))) (by norm_num : (0:ℝ) ≤ 2))

private theorem kernel_norm_le {h : ℝ → ℝ} {s : ℂ} (hs : s ∈ verticalClosedStrip 0 1)
    {x : ℝ} (hx : 0 ≤ x) : ‖kernel h s x‖ ≤ |2 * h x| := by
  obtain ⟨hs0, hs1⟩ : 0 ≤ s.re ∧ s.re ≤ 1 := hs
  have hc : Real.cosh (((s - ((1/2 : ℝ) : ℂ)) * x).re) ≤ Real.cosh (x / 2) := by
    apply Real.cosh_le_cosh.mpr
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, abs_mul, abs_of_nonneg hx, abs_of_nonneg (show 0 ≤ x / 2 by positivity)]
    have ha : |s.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [mul_le_mul_of_nonneg_right ha hx]
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.cosh_pos _)]
  calc
    _ ≤ (|2 * h x| / Real.cosh (x / 2)) * Real.cosh (x / 2) :=
      mul_le_mul_of_nonneg_left ((norm_cosh_le _).trans hc) (by positivity)
    _ = _ := div_mul_cancel₀ _ (Real.cosh_pos _).ne'

/-- Uniform norm control on the entire closed strip, including arbitrary imaginary part. -/
theorem compactTransform_norm_le {h : ℝ → ℝ} (hh : Continuous h) (T : ℝ) {s : ℂ}
    (hs : s ∈ verticalClosedStrip 0 1) :
    ‖compactTransform h T s‖ ≤ ∫ x in Icc 0 T, |2 * h x| := by
  apply norm_integral_le_of_norm_le ((show Continuous (fun x ↦ |2 * h x|) by fun_prop).integrableOn_Icc)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := T))] with x hx
  exact kernel_norm_le hs hx.1

private theorem re_cosh (w : ℂ) :
    (Complex.cosh w).re = Real.cosh w.re * Real.cos w.im := by
  rw [Complex.cosh, Real.cosh_eq]
  simp [Complex.exp_re, Complex.div_ofNat_re]
  ring

private theorem kernel_boundary (h : ℝ → ℝ) (s : ℂ) (x : ℝ) (hs : s.re = 0 ∨ s.re = 1) :
    (kernel h s x).re = 2 * h x * Real.cos (s.im * x) := by
  have ha : Real.cosh ((s.re - 1/2) * x) = Real.cosh (x/2) := by
    rcases hs with hs | hs
    · rw [hs, show ((0:ℝ)-1/2)*x = -(x/2) by ring, Real.cosh_neg]
    · rw [hs, show ((1:ℝ)-1/2)*x = x/2 by ring]
  simp only [kernel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_cosh, Complex.sub_re, mul_zero, Complex.mul_im, Complex.sub_im, zero_add, ha]
  field_simp [(Real.cosh_pos (x/2)).ne']

/-- On either boundary the real part is precisely the same cosine transform. -/
theorem compactTransform_boundary_re {h : ℝ → ℝ} (hh : Continuous h) (T : ℝ) (s : ℂ)
    (hs : s.re = 0 ∨ s.re = 1) : (compactTransform h T s).re = cosineTransform h T s.im := by
  have hi : IntegrableOn (kernel h s) (Icc 0 T) :=
    ((continuous_kernel hh).uncurry_left s).integrableOn_Icc
  change RCLike.re (∫ x in Icc 0 T, kernel h s x) = _
  rw [← integral_re hi]
  exact setIntegral_congr_fun measurableSet_Icc (fun x _ ↦ kernel_boundary h s x hs)

/-- A nonnegative cosine transform at all real frequencies gives strip positivity. -/
theorem compactTransform_re_nonneg {h : ℝ → ℝ} (hh : Continuous h) (T : ℝ)
    (hcos : ∀ t : ℝ, 0 ≤ cosineTransform h T t) {s : ℂ} (hs : s ∈ verticalClosedStrip 0 1) :
    0 ≤ (compactTransform h T s).re := by
  apply re_nonneg_on_strip (compactTransform_differentiable hh T).diffContOnCl
    ⟨_, fun _ hz ↦ compactTransform_norm_le hh T hz⟩ _ _ hs
  · intro z hz
    rw [compactTransform_boundary_re hh T z (Or.inl hz)]
    exact hcos _
  · intro z hz
    rw [compactTransform_boundary_re hh T z (Or.inr hz)]
    exact hcos _

end Proofs.Beal.ElevenWeilStrip
