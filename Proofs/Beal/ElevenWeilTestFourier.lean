module

public import Proofs.Beal.ElevenWeilPrimeWeight
public import Proofs.Beal.ElevenWeilTestSmooth
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Fourier inversion for one Dirichlet term in the explicit formula -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilTestFourier

open MeasureTheory Set Real Complex ElevenWeilStrip ElevenWeilAutocorrelation ElevenWeilPrimeWeight
open ElevenWeilTestSmooth
open scoped FourierTransform Interval

/-- A vertical line in frequencies measured in cycles. -/
def line (σ u : ℝ) : ℂ := (σ : ℂ) - ((2*π*u : ℝ) : ℂ)*I

/-- The compact test with the real or complex exponential factor in the Mellin variable. -/
def tilted (h : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  ((h x / Real.cosh (x/2) : ℝ) : ℂ) * Complex.exp ((s-((1/2 : ℝ):ℂ))*x)

theorem continuous_tilted {h : ℝ → ℝ} (hh : Continuous h) (s : ℂ) :
    Continuous (tilted h s) := by
  unfold tilted
  fun_prop (disch := intros; positivity)

theorem integrable_tilted {h : ℝ → ℝ} (hh : Continuous h) {T : ℝ}
    (hs : ∀ x ∉ Icc (-T) T, h x = 0) (s : ℂ) : Integrable (tilted h s) :=
  (continuous_tilted hh s).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Icc (-T) T) isCompact_Icc (fun x hx => by simp [tilted, hs x hx]))

theorem compactTransform_eq_integral {h : ℝ → ℝ} (hh : Continuous h)
    (he : ∀ x, h (-x) = h x) {T : ℝ} (hT : 0 ≤ T) (hs : ∀ x ∉ Icc (-T) T, h x = 0)
    (s : ℂ) : compactTransform h T s = ∫ x : ℝ, tilted h s x := by
  let f := tilted h s
  have hc : Continuous f := continuous_tilted hh s
  have hsum (x : ℝ) : kernel h s x = f (-x) + f x := by
    simp only [f, kernel, tilted, he, neg_div, Real.cosh_neg, ofReal_neg,
      mul_neg, Complex.cosh]
    push_cast
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-T) T)
    (fun x hx => show tilted h s x = 0 by simp [tilted, hs x hx])]
  simp only [compactTransform, hsum, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hm : IntervalIntegrable (fun x : ℝ => f (-x)) volume 0 T :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hm (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

/-- On vertical lines the height transform is the ordinary Fourier transform of a compact test. -/
theorem compactTransform_line {h : ℝ → ℝ} (hh : Continuous h) (he : ∀ x, h (-x) = h x)
    {T : ℝ} (hT : 0 ≤ T) (hs : ∀ x ∉ Icc (-T) T, h x = 0) (σ u : ℝ) :
    compactTransform h T (line σ u) = 𝓕 (tilted h σ) u := by
  rw [compactTransform_eq_integral hh he hT hs, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  unfold tilted line
  rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Fourier inversion with the vertical factor exp(−sy). The scale in line absorbs 2π. -/
theorem inverse_vertical {h : ℝ → ℝ} (hh : Continuous h) (he : ∀ x, h (-x) = h x)
    {T : ℝ} (hT : 0 ≤ T) (hs : ∀ x ∉ Icc (-T) T, h x = 0) (σ y : ℝ)
    (hf : Integrable (𝓕 (tilted h σ))) :
    (∫ u : ℝ, Complex.exp (-(line σ u)*y) * compactTransform h T (line σ u)) =
      ((h y / Real.cosh (y/2) : ℝ) : ℂ) * Complex.exp ((-((1/2:ℝ):ℂ))*y) := by
  have hinv := (integrable_tilted hh hs (σ : ℂ)).fourierInv_fourier_eq
    hf ((continuous_tilted hh (σ : ℂ)).continuousAt (x := y))
  simp only [Real.fourierInv_eq', Real.inner_apply] at hinv
  calc
    _ = Complex.exp (-(σ : ℂ)*y) * ∫ u : ℝ,
        Complex.exp ((↑(2*π*(u*y)) : ℂ)*I) • 𝓕 (tilted h σ) u := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      rw [compactTransform_line hh he hT hs, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      unfold line
      push_cast
      ring
    _ = _ := by
      rw [hinv, tilted, mul_left_comm, ← Complex.exp_add]
      congr 2
      ring

/-- For a twice continuously differentiable compact test the Fourier inversion hypothesis follows
from the explicit quadratic derivative bound. -/
theorem integrable_fourier_of_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Integrable (𝓕 f) := by
  have hsupport (k : ℕ) : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hc
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hi (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport (hsupport k)
  let M := (∫ v, ‖f v‖) + (4*π^2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖
  have hmaj := integrable_inv_one_add_sq.const_mul M
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hf.continuous.integrable_of_hasCompactSupport hc)
  apply hmaj.mono' hcont.aestronglyMeasurable
  filter_upwards with u
  change ‖𝓕 f u‖ ≤ M * (1+u^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact Real.one_add_sq_mul_norm_fourier_le hf hi u

/-- At an arithmetic frequency the Dirichlet exponential and the real tilt cancel. -/
theorem dirichlet_vertical {h : ℝ → ℝ} (hh : Continuous h) (he : ∀ x, h (-x) = h x)
    {T : ℝ} (hT : 0 ≤ T) (hs : ∀ x ∉ Icc (-T) T, h x = 0) (σ : ℝ) {n : ℝ} (hn : 0 < n)
    (hf : Integrable (𝓕 (tilted h σ))) :
    (∫ u : ℝ, (n : ℂ)^(-line σ u) * compactTransform h T (line σ u)) =
      ((h (Real.log n) / Real.cosh (Real.log n/2) / Real.sqrt n : ℝ) : ℂ) := by
  have hv := inverse_vertical hh he hT hs σ (Real.log n) hf
  have e : Complex.exp ((-((1/2:ℝ):ℂ))*↑(Real.log n)) = ((Real.sqrt n : ℂ)⁻¹) := by
    rw [show (-((1/2:ℝ):ℂ))*↑(Real.log n) = ((-(Real.log n/2):ℝ):ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_neg, Real.exp_half, Real.exp_log hn, Complex.ofReal_inv]
  rw [e] at hv
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_log hn.le, mul_comm (↑(Real.log n) : ℂ)]
  simpa only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv] using hv

/-- The actual compact test is Fourier integrable on every vertical line. -/
theorem scaled_fourier_integrable {B : ℝ} (hB : 0 < B) (σ : ℝ) :
    Integrable (𝓕 (tilted (scaledKernel B) σ)) := by
  apply integrable_fourier_of_smooth
  · have hh : ContDiff ℝ 2 (scaledKernel B) := (scaledKernel_contDiff_four B).of_le (by norm_num)
    have hc : ContDiff ℝ 2 (fun x : ℝ => scaledKernel B x / Real.cosh (x/2)) := by
      fun_prop (disch := intros; positivity)
    have hcast : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold tilted
    exact (hcast.comp hc).mul (by fun_prop)
  · apply HasCompactSupport.intro (K := Icc (-(2*B)) (2*B)) isCompact_Icc
    intro x hx
    simp [tilted, scaledKernel_zero_of_notMem hB hx]

/-- The two oriented sides of the explicit formula contribute the B94 prime-power weight. -/
theorem prime_vertical {B : ℝ} (hB : 0 < B) (σ : ℝ) {q j : ℕ} (hq : 2 ≤ q) :
    ((2 * Real.log q : ℝ) : ℂ) * (∫ u : ℝ, ((q^j : ℕ) : ℂ)^(-line σ u) *
      compactTransform (scaledKernel B) (2*B) (line σ u)) = (primeWeight B q j : ℂ) := by
  have hp : (0 : ℝ) < (q^j : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
  have hd := dirichlet_vertical (scaledKernel_contDiff_four B).continuous (scaledKernel_even B)
    (by linarith : 0 ≤ 2*B) (fun _ => scaledKernel_zero_of_notMem hB) σ hp
    (scaled_fourier_integrable hB σ)
  rw [Complex.ofReal_natCast] at hd
  rw [hd, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← explicit_eq_primeWeight B hq]
  ring

end Proofs.Beal.ElevenWeilTestFourier
