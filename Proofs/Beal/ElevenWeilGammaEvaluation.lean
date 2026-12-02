module

public import Proofs.Beal.ElevenWeilGammaGeometric
public import Proofs.Beal.ElevenWeilGammaResolvent
public import Proofs.Beal.ElevenWeilDigammaIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Evaluation of the archimedean part of the signed explicit formula -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilGammaEvaluation

open Complex Real MeasureTheory Set Filter ElevenWeilAutocorrelation ElevenWeilShape
open ElevenWeilTestSmooth ElevenWeilStrip ElevenWeilTestFourier ElevenWeilGammaKernels
open ElevenWeilGammaGeometric ElevenWeilGammaResolvent ElevenWeilDigammaIntegral
open scoped FourierTransform

theorem test_integrable {B : ℝ} (hB : 0 < B) : Integrable (rightTest B) := by
  have h : rightTest B = 𝓕 (tilted (scaledKernel B) 2) := by
    funext u
    exact compactTransform_line (scaledKernel_contDiff_four B).continuous (scaledKernel_even B)
      (by linarith : 0 ≤ 2*B) (fun _ => scaledKernel_zero_of_notMem hB) 2 u
  rw [h]
  exact scaled_fourier_integrable hB 2

theorem test_mass {B : ℝ} (hB : 0 < B) : (∫ u : ℝ, rightTest B u) = 1 := by
  have hm := vertical_mass (scaledKernel_contDiff_four B).continuous (scaledKernel_even B)
    (by linarith : 0 ≤ 2*B) (fun _ => scaledKernel_zero_of_notMem hB) 2 (scaled_fourier_integrable hB 2)
  simpa only [rightTest, scaledKernel, zero_div, ElevenWeilKernel.normalizedKernel_zero,
    Complex.ofReal_one] using hm

private def kernelF (B a x : ℝ) :=
  scaledKernel B x / Real.cosh (x/2) * Real.exp (-(a+1/2)*x)

private theorem kernelF_int (B a : ℝ) (hB : 0 < B) : Integrable (kernelF B a) := by
  have hc := (scaledKernel_contDiff_four B).continuous
  apply Continuous.integrable_of_hasCompactSupport
  · unfold kernelF
    fun_prop (disch := intros; positivity)
  · apply HasCompactSupport.intro (K := Icc (-(2*B)) (2*B)) isCompact_Icc
    intro x hx
    simp [kernelF, scaledKernel_zero_of_notMem hB hx]

private theorem inv_term_int {B a : ℝ} (hB : 0 < B) (ha : 0 ≤ a) :
    Integrable (fun u : ℝ => (line 2 u+(a:ℂ))⁻¹*rightTest B u) := by
  have hφ := (test_integrable hB).norm
  apply hφ.mono'
  · exact (show Measurable (fun u : ℝ => (line 2 u+(a:ℂ))⁻¹) by unfold line; fun_prop).aestronglyMeasurable.mul
      (test_integrable hB).aestronglyMeasurable
  · filter_upwards with u
    have hn : 1 ≤ ‖line 2 u+(a:ℂ)‖ := le_trans
      (by simp [line]; linarith) (Complex.re_le_norm _)
    rw [norm_mul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (by linarith)).mpr hn)

/-- Match an individual integrated reciprocal difference with its real exponential term. -/
theorem paired_term {B m : ℝ} (hB : 0 < B) (hm : 0 < m) (n : ℕ) :
    (∫ u : ℝ, diffTerm n (line 2 u/m)*rightTest B u) =
      ((∫ x : ℝ in Ioi 0, placeTerm m (scaledKernel B x) n x) : ℝ) := by
  let a : ℝ := m*n
  let c : ℝ := m*((n:ℝ)+1)
  have ha : 0 ≤ a := mul_nonneg hm.le (by positivity)
  have hc : 0 < c := mul_pos hm (by positivity)
  have hsplit (u : ℝ) : diffTerm n (line 2 u/m)*rightTest B u =
      (1+(n:ℂ))⁻¹*rightTest B u - (m:ℂ)*((line 2 u+(a:ℂ))⁻¹*rightTest B u) := by
    have hm' : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have harg : line 2 u / (m:ℂ) + n = (line 2 u+(a:ℂ))/m := by
      dsimp [a]
      push_cast
      field_simp
    rw [diffTerm, harg, inv_div]
    ring
  have htime (x : ℝ) : placeTerm m (scaledKernel B x) n x =
      m*Real.exp (-c*x) - m*kernelF B a x := by
    unfold placeTerm kernelF
    rw [← Real.exp_nat_mul]
    have h₁ : Real.exp ((n:ℝ)*(-m*x))*Real.exp (-m*x) = Real.exp (-c*x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c]
      ring
    have h₂ : Real.exp ((n:ℝ)*(-m*x))*Real.exp (-x/2) = Real.exp (-(a+1/2)*x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [a]
      ring
    linear_combination m*h₁ - (m*(scaledKernel B x / Real.cosh (x/2)))*h₂
  have hconst : m * (∫ x : ℝ in Ioi 0, Real.exp (-c*x)) = (1+(n:ℝ))⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
    dsimp [c]
    field_simp [hm.ne']
    ring
  have hv := scaled_vertical_resolvent (a := a) hB (by linarith : 0 < 2+a)
  change (∫ u : ℝ, (line 2 u+(a:ℂ))⁻¹*rightTest B u) =
    ∫ x : ℝ in Ioi 0, (kernelF B a x : ℂ) at hv
  rw [integral_complex_ofReal] at hv
  simp_rw [hsplit, htime]
  rw [integral_sub ((test_integrable hB).const_mul _) ((inv_term_int hB ha).const_mul _),
    integral_const_mul, integral_const_mul, test_mass hB, mul_one, show
      (∫ u : ℝ, (line 2 u+(a:ℂ))⁻¹*rightTest B u) = _ from hv,
    integral_sub ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul m)
      ((kernelF_int B a hB).integrableOn.const_mul m), integral_const_mul, integral_const_mul, hconst]
  push_cast
  rfl

/-- The integral of ψ(s/m)−ψ(1) equals the actual summed B95 place kernel. -/
theorem digamma_difference_value {B m : ℝ} (hB : 0 < B) (hm : m=1 ∨ m=2) :
    (∫ u : ℝ, (digamma (line 2 u/m)-digamma 1)*rightTest B u) =
      ((∫ x : ℝ in Ioi 0, placeKernel m (scaledKernel B x) x) : ℝ) := by
  have h := integrated_digamma_series hB hm
  have hp : 0 < m := by rcases hm with rfl | rfl <;> norm_num
  simp_rw [paired_term hB hp] at h
  exact h.unique (Complex.hasSum_ofReal.mpr (hasSum_place_terms hB hm))

end Proofs.Beal.ElevenWeilGammaEvaluation
