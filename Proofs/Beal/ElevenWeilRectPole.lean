module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The oriented rectangle integral of a simple pole -/

@[expose] public noncomputable section
namespace Proofs.Beal.ElevenWeilRectPole

open MeasureTheory Complex Set
open scoped Real Interval

/-- The counterclockwise rectangle boundary, parametrized as in Cauchy-Goursat. -/
def boundary (xmin xmax ymin ymax : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in xmin..xmax, f (x + ymin * I)) - (∫ x : ℝ in xmin..xmax, f (x + ymax * I)) +
    I * (∫ y : ℝ in ymin..ymax, f (xmax + y * I)) - I * (∫ y : ℝ in ymin..ymax, f (xmin + y * I))

/-- The four interval integrals which permit addition under the contour integral. -/
structure EdgeIntegrable (xmin xmax ymin ymax : ℝ) (f : ℂ → ℂ) : Prop where
  bottom : IntervalIntegrable (fun x : ℝ => f (x + ymin * I)) volume xmin xmax
  top : IntervalIntegrable (fun x : ℝ => f (x + ymax * I)) volume xmin xmax
  right : IntervalIntegrable (fun y : ℝ => f (xmax + y * I)) volume ymin ymax
  left : IntervalIntegrable (fun y : ℝ => f (xmin + y * I)) volume ymin ymax

variable {xmin xmax ymin ymax : ℝ}

/-- Continuity on the closed rectangle gives integrability on each boundary segment. -/
theorem edgeIntegrable_of_continuousOn {f : ℂ → ℂ} (hx : xmin ≤ xmax) (hy : ymin ≤ ymax)
    (hc : ContinuousOn f (Icc xmin xmax ×ℂ Icc ymin ymax)) :
    EdgeIntegrable xmin xmax ymin ymax f := by
  have hor (y : ℝ) (hy' : y ∈ Icc ymin ymax) :
      IntervalIntegrable (fun x : ℝ => f (x + y*I)) volume xmin xmax := by
    have hm : MapsTo (fun x : ℝ => (x : ℂ) + y*I) (Icc xmin xmax) (Icc xmin xmax ×ℂ Icc ymin ymax) := by
      intro x h
      exact ⟨by simpa using h, by simpa using hy'⟩
    exact (hc.comp (by fun_prop) hm).intervalIntegrable_of_Icc hx
  have ver (x : ℝ) (hx' : x ∈ Icc xmin xmax) :
      IntervalIntegrable (fun y : ℝ => f (x + y*I)) volume ymin ymax := by
    have hm : MapsTo (fun y : ℝ => (x : ℂ) + y*I) (Icc ymin ymax) (Icc xmin xmax ×ℂ Icc ymin ymax) := by
      intro y h
      exact ⟨by simpa using hx', by simpa using h⟩
    exact (hc.comp (by fun_prop) hm).intervalIntegrable_of_Icc hy
  exact ⟨hor _ (left_mem_Icc.mpr hy), hor _ (right_mem_Icc.mpr hy),
    ver _ (right_mem_Icc.mpr hx), ver _ (left_mem_Icc.mpr hx)⟩

theorem EdgeIntegrable.const_mul {f : ℂ → ℂ} (hf : EdgeIntegrable xmin xmax ymin ymax f) (c : ℂ) :
    EdgeIntegrable xmin xmax ymin ymax (fun z => c*f z) :=
  ⟨hf.bottom.const_mul c, hf.top.const_mul c, hf.right.const_mul c, hf.left.const_mul c⟩

theorem EdgeIntegrable.sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, EdgeIntegrable xmin xmax ymin ymax (f i)) :
    EdgeIntegrable xmin xmax ymin ymax (fun z => ∑ i ∈ S, f i z) := by
  constructor
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun i hi => (hf i hi).bottom)
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun i hi => (hf i hi).top)
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun i hi => (hf i hi).right)
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun i hi => (hf i hi).left)

/-- Replacing the integrand on the four closed sides preserves its boundary integral. -/
theorem boundary_congr {f g : ℂ → ℂ}
    (hb : ∀ x ∈ uIcc xmin xmax, f (x + ymin*I) = g (x + ymin*I))
    (ht : ∀ x ∈ uIcc xmin xmax, f (x + ymax*I) = g (x + ymax*I))
    (hr : ∀ y ∈ uIcc ymin ymax, f (xmax + y*I) = g (xmax + y*I))
    (hl : ∀ y ∈ uIcc ymin ymax, f (xmin + y*I) = g (xmin + y*I)) :
    boundary xmin xmax ymin ymax f = boundary xmin xmax ymin ymax g := by
  unfold boundary
  rw [intervalIntegral.integral_congr (fun x hx => hb x hx),
    intervalIntegral.integral_congr (fun x hx => ht x hx),
    intervalIntegral.integral_congr (fun y hy => hr y hy),
    intervalIntegral.integral_congr (fun y hy => hl y hy)]

theorem boundary_add {f g : ℂ → ℂ} (hf : EdgeIntegrable xmin xmax ymin ymax f)
    (hg : EdgeIntegrable xmin xmax ymin ymax g) :
    boundary xmin xmax ymin ymax (fun z => f z + g z) =
      boundary xmin xmax ymin ymax f + boundary xmin xmax ymin ymax g := by
  simp only [boundary, intervalIntegral.integral_add hf.bottom hg.bottom,
    intervalIntegral.integral_add hf.top hg.top, intervalIntegral.integral_add hf.right hg.right,
    intervalIntegral.integral_add hf.left hg.left]
  ring

theorem boundary_const_mul (c : ℂ) (f : ℂ → ℂ) :
    boundary xmin xmax ymin ymax (fun z => c * f z) = c * boundary xmin xmax ymin ymax f := by
  simp only [boundary, intervalIntegral.integral_const_mul]
  ring

theorem boundary_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, EdgeIntegrable xmin xmax ymin ymax (f i)) :
    boundary xmin xmax ymin ymax (fun z => ∑ i ∈ S, f i z) =
      ∑ i ∈ S, boundary xmin xmax ymin ymax (f i) := by
  unfold boundary
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).bottom),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).top),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).right),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).left)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- Cauchy-Goursat for this boundary functional. -/
theorem boundary_eq_zero {f : ℂ → ℂ} (hx : xmin ≤ xmax) (hy : ymin ≤ ymax)
    (hc : ContinuousOn f (Icc xmin xmax ×ℂ Icc ymin ymax))
    (hd : DifferentiableOn ℂ f (Ioo xmin xmax ×ℂ Ioo ymin ymax)) :
    boundary xmin xmax ymin ymax f = 0 := by
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (⟨xmin, ymin⟩ : ℂ) (⟨xmax, ymax⟩ : ℂ)
  simpa only [boundary, smul_eq_mul] using h (by simpa [Set.uIcc_of_le hx, Set.uIcc_of_le hy] using hc)
    (by simpa [min_eq_left hx, max_eq_right hx, min_eq_left hy, max_eq_right hy] using hd)

private def offset (p : ℂ) (x y : ℝ) : ℂ := x + y * I - p

@[simp] private theorem offset_re (p : ℂ) (x y : ℝ) : (offset p x y).re = x - p.re := by
  simp [offset]

@[simp] private theorem offset_im (p : ℂ) (x y : ℝ) : (offset p x y).im = y - p.im := by
  simp [offset]

private theorem horizontal_cont (p : ℂ) (y : ℝ) (hy : y ≠ p.im) :
    Continuous (fun x : ℝ => (offset p x y)⁻¹) := by
  apply Continuous.inv₀ (by unfold offset; fun_prop)
  intro x he
  have h := congrArg Complex.im he
  simp [hy, sub_eq_zero] at h

private theorem vertical_cont (p : ℂ) (x : ℝ) (hx : x ≠ p.re) :
    Continuous (fun y : ℝ => (offset p x y)⁻¹) := by
  apply Continuous.inv₀ (by unfold offset; fun_prop)
  intro y he
  have h := congrArg Complex.re he
  simp [hx, sub_eq_zero] at h

theorem edgeIntegrable_inv_sub (p : ℂ) (hx₀ : xmin < p.re) (hx₁ : p.re < xmax)
    (hy₀ : ymin < p.im) (hy₁ : p.im < ymax) :
    EdgeIntegrable xmin xmax ymin ymax (fun z => (z - p)⁻¹) :=
  ⟨(horizontal_cont p ymin hy₀.ne).intervalIntegrable _ _, (horizontal_cont p ymax hy₁.ne').intervalIntegrable _ _,
   (vertical_cont p xmax hx₁.ne').intervalIntegrable _ _, (vertical_cont p xmin hx₀.ne).intervalIntegrable _ _⟩

/-- Integrate the derivative of the principal logarithm along an affine segment in its slit plane. -/
private theorem log_segment (a b : ℝ) (g : ℂ → ℂ) (v : ℂ)
    (hg : ∀ z, HasDerivAt g v z) (h : ∀ t : ℝ, g t ∈ slitPlane) :
    v * (∫ t : ℝ in a..b, (g t)⁻¹) = log (g b) - log (g a) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    simpa only [Function.comp_def, mul_comm] using
      ((hasDerivAt_log (h t)).comp (t : ℂ) (hg _)).comp_ofReal
  · have hc : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
    exact (continuous_const.mul ((hc.comp continuous_ofReal).inv₀ (fun t => slitPlane_ne_zero (h t)))).intervalIntegrable _ _

private theorem horizontal_log (p : ℂ) (y : ℝ) (hy : y ≠ p.im) :
    (∫ x : ℝ in xmin..xmax, (offset p x y)⁻¹) = log (offset p xmax y) - log (offset p xmin y) := by
  simpa only [one_mul, offset] using log_segment xmin xmax (fun z => z + y*I - p) 1
    (fun z => ((hasDerivAt_id z).add_const _).sub_const _)
    (fun t => mem_slitPlane_iff.mpr <| Or.inr (by change (offset p t y).im ≠ 0; simpa using sub_ne_zero.mpr hy))

private theorem right_log (p : ℂ) (hx : p.re < xmax) :
    I * (∫ y : ℝ in ymin..ymax, (offset p xmax y)⁻¹) =
      log (offset p xmax ymax) - log (offset p xmax ymin) := by
  apply log_segment ymin ymax (fun z => xmax + z*I - p) I
  · intro z
    simpa using (((hasDerivAt_id z).mul_const I).const_add (xmax : ℂ)).sub_const p
  · intro t
    exact mem_slitPlane_iff.mpr <| Or.inl (by change 0 < (offset p xmax t).re; simpa using sub_pos.mpr hx)

private theorem left_log (p : ℂ) (hx : xmin < p.re) :
    I * (∫ y : ℝ in ymin..ymax, (offset p xmin y)⁻¹) =
      log (-(offset p xmin ymax)) - log (-(offset p xmin ymin)) := by
  have h := log_segment ymin ymax (fun z => -(xmin + z*I - p)) (-I)
    (fun z => by
      have hg : (fun w : ℂ => -(xmin + w*I - p)) = (fun w : ℂ => (p - xmin) + w * (-I)) := by
        funext w
        ring
      rw [hg]
      simpa using ((hasDerivAt_id z).mul_const (-I)).const_add (p - xmin))
    (fun t => mem_slitPlane_iff.mpr <| Or.inl (by change 0 < (-(offset p xmin t)).re; simp; linarith))
  simpa only [offset, inv_neg, intervalIntegral.integral_neg, neg_mul_neg] using h

/-- An interior simple pole of residue one contributes exactly two pi i. -/
theorem boundary_inv_sub (p : ℂ) (hx₀ : xmin < p.re) (hx₁ : p.re < xmax)
    (hy₀ : ymin < p.im) (hy₁ : p.im < ymax) :
    boundary xmin xmax ymin ymax (fun z => (z - p)⁻¹) = 2 * Real.pi * I := by
  unfold boundary
  change (∫ x : ℝ in xmin..xmax, (offset p x ymin)⁻¹) - (∫ x : ℝ in xmin..xmax, (offset p x ymax)⁻¹) +
    I * (∫ y : ℝ in ymin..ymax, (offset p xmax y)⁻¹) - I * (∫ y : ℝ in ymin..ymax, (offset p xmin y)⁻¹) = _
  rw [horizontal_log p ymin hy₀.ne, horizontal_log p ymax hy₁.ne', right_log p hx₁, left_log p hx₀]
  have hp : 0 < (offset p xmin ymax).im := by simpa using sub_pos.mpr hy₁
  have hn : (offset p xmin ymin).im < 0 := by simpa using sub_neg.mpr hy₀
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hp,
    arg_neg_eq_arg_add_pi_of_im_neg hn, ofReal_sub, ofReal_add]
  ring

end Proofs.Beal.ElevenWeilRectPole
