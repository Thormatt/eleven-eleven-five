module

public import Proofs.Beal.ElevenWeilTestFourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Laplace kernels for the Gamma terms of the explicit formula -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilGammaResolvent

open Set Filter Complex Real MeasureTheory
open ElevenWeilStrip ElevenWeilTestFourier ElevenWeilTestSmooth ElevenWeilAutocorrelation
open scoped FourierTransform

/-- Fourier inversion at zero gives the total mass of the vertical test. -/
theorem vertical_mass {h : ℝ → ℝ} (hh : Continuous h) (he : ∀ x, h (-x) = h x)
    {T : ℝ} (hT : 0 ≤ T) (hs : ∀ x ∉ Icc (-T) T, h x = 0)
    (σ : ℝ) (hf : Integrable (𝓕 (tilted h σ))) :
    (∫ u : ℝ, compactTransform h T (line σ u)) = (h 0 : ℂ) := by
  simpa using inverse_vertical hh he hT hs σ 0 hf

/-- Pair a right-line reciprocal with the Fourier test. Its Laplace integral puts the
test on the positive real axis with exponential rate a + 1/2. -/
theorem vertical_resolvent {h : ℝ → ℝ} (hh : Continuous h) (he : ∀ x, h (-x) = h x)
    {T : ℝ} (hT : 0 ≤ T) (hs : ∀ x ∉ Icc (-T) T, h x = 0)
    {σ a : ℝ} (ha : 0 < σ+a) (hf : Integrable (𝓕 (tilted h σ))) :
    (∫ u : ℝ, (line σ u + a)⁻¹ * compactTransform h T (line σ u)) =
      ∫ x : ℝ in Ioi 0, ((h x / Real.cosh (x/2) * Real.exp (-(a+1/2)*x) : ℝ) : ℂ) := by
  let φ := fun u => compactTransform h T (line σ u)
  let L := fun (u x : ℝ) => Complex.exp (-(line σ u + (a : ℂ)) * x) * φ u
  have hline : Continuous (line σ) := by unfold line; fun_prop
  have hφ : Continuous φ := (compactTransform_differentiable hh T).continuous.comp hline
  have hI : Integrable φ := by simpa only [φ, compactTransform_line hh he hT hs] using hf
  have hreal (u : ℝ) : (-(line σ u + (a : ℂ))).re = -(σ+a) := by simp [line]
  have hl (u : ℝ) : (∫ x : ℝ in Ioi 0, L u x) = (line σ u + a)⁻¹ * φ u := by
    simp only [L, integral_mul_const]
    rw [integral_exp_mul_complex_Ioi (show (-(line σ u + (a:ℂ))).re < 0 by rw [hreal]; linarith)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  have hi : Integrable (Function.uncurry L) (volume.prod (volume.restrict (Ioi 0))) := by
    have hm := hI.norm.mul_prod (integrableOn_exp_mul_Ioi (a := -(σ+a)) (by linarith) 0)
    have hc : Continuous (Function.uncurry L) := by
      change Continuous (fun p : ℝ × ℝ => Complex.exp (-(line σ p.1 + (a:ℂ)) * p.2) * φ p.1)
      fun_prop
    apply hm.mono' hc.aestronglyMeasurable
    filter_upwards with p
    change ‖Complex.exp (-(line σ p.1 + (a : ℂ)) * p.2) * φ p.1‖ ≤
      ‖φ p.1‖ * Real.exp (-(σ+a)*p.2)
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, hreal, mul_comm]
  have hu (x : ℝ) : (∫ u : ℝ, L u x) =
      ((h x / Real.cosh (x/2) * Real.exp (-(a+1/2)*x) : ℝ) : ℂ) := by
    have hex (u : ℝ) : L u x = Complex.exp (-(a:ℂ)*x) *
        (Complex.exp (-(line σ u)*x) * φ u) := by
      unfold L
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [hex]
    rw [integral_const_mul, show (∫ u : ℝ, Complex.exp (-(line σ u)*x)*φ u) = _ from
      inverse_vertical hh he hT hs σ x hf]
    rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  change (∫ u : ℝ, (line σ u + a)⁻¹ * φ u) = _
  simp_rw [← hl]
  rw [integral_integral_swap hi]
  simp_rw [hu]

/-- The actual compact test satisfies all inversion and absolute integrability hypotheses. -/
theorem scaled_vertical_resolvent {B σ a : ℝ} (hB : 0 < B) (ha : 0 < σ+a) :
    (∫ u : ℝ, (line σ u + a)⁻¹ * compactTransform (scaledKernel B) (2*B) (line σ u)) =
      ∫ x : ℝ in Ioi 0, ((scaledKernel B x / Real.cosh (x/2) *
        Real.exp (-(a+1/2)*x) : ℝ) : ℂ) :=
  vertical_resolvent (scaledKernel_contDiff_four B).continuous (scaledKernel_even B)
    (by linarith) (fun _ => scaledKernel_zero_of_notMem hB) ha (scaled_fourier_integrable hB σ)

end Proofs.Beal.ElevenWeilGammaResolvent
