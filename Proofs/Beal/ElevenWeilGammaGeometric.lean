module

public import Proofs.Beal.ElevenWeilGammaKernels
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Absolute summation of the Gamma kernels after cancellation at zero -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilGammaGeometric

open MeasureTheory Filter Real Set
open ElevenWeilGammaKernels ElevenWeilAutocorrelation

private theorem geom {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (v : ℝ) :
    HasSum (fun n : ℕ => r^n * ((1-r)*v)) v := by
  convert (hasSum_geometric_of_lt_one hr hr').mul_right ((1-r)*v) using 1
  field_simp [(sub_pos.mpr hr').ne']

/-- Geometric weights times a common real factor have absolutely summable integrals
whenever the factor is integrable and the ratio belongs to [0,1) almost everywhere. -/
theorem hasSum_integral_geometric {r G : ℝ → ℝ} {μ : Measure ℝ}
    (hG : Integrable G μ) (hr : Measurable r) (hrange : ∀ᵐ x ∂μ, 0 ≤ r x ∧ r x < 1) :
    HasSum (fun n : ℕ => ∫ x, r x ^ n * ((1-r x)*G x) ∂μ) (∫ x, G x ∂μ) := by
  let b := fun (n : ℕ) (x : ℝ) => r x ^ n * ((1-r x)*‖G x‖)
  apply hasSum_integral_of_dominated_convergence b
  · intro n
    exact (hr.pow_const n).aestronglyMeasurable.mul
      ((measurable_const.sub hr).aestronglyMeasurable.mul hG.aestronglyMeasurable)
  · intro n
    filter_upwards [hrange] with x hx
    change ‖r x ^ n * ((1-r x)*G x)‖ ≤ r x ^ n * ((1-r x)*‖G x‖)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1 _),
      Real.norm_of_nonneg (sub_nonneg.mpr hx.2.le)]
  · filter_upwards [hrange] with x hx
    exact (geom hx.1 hx.2 ‖G x‖).summable
  · apply hG.norm.congr
    filter_upwards [hrange] with x hx
    exact (geom hx.1 hx.2 ‖G x‖).tsum_eq.symm
  · filter_upwards [hrange] with x hx
    exact geom hx.1 hx.2 (G x)

/-- The paired reciprocal terms have a common geometric factor. -/
def placeTerm (m H : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-m*x)^n * (m*(Real.exp (-m*x) - H/Real.cosh (x/2)*Real.exp (-x/2)))

theorem hasSum_place_terms {B m : ℝ} (hB : 0 < B) (hm : m = 1 ∨ m = 2) :
    HasSum (fun n : ℕ => ∫ x : ℝ in Ioi 0, placeTerm m (scaledKernel B x) n x)
      (∫ x : ℝ in Ioi 0, placeKernel m (scaledKernel B x) x) := by
  have hmpos : 0 < m := by rcases hm with rfl | rfl <;> norm_num
  have hr (x : ℝ) (hx : 0 < x) : Real.exp (-m*x) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hmpos) hx)
  have hv := hasSum_integral_geometric (place_integrable hB hm)
    (r := fun x => Real.exp (-m*x)) (by fun_prop)
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx =>
      ⟨(Real.exp_pos _).le,hr x hx⟩)
  apply hv.congr_fun
  intro n
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  apply congrArg (fun v : ℝ => Real.exp (-m*x)^n * v)
  exact (mul_div_cancel₀ _ (sub_pos.mpr (hr x hx)).ne').symm

end Proofs.Beal.ElevenWeilGammaGeometric
