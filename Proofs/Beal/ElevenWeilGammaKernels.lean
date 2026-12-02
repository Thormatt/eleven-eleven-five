module

public import Proofs.Beal.ElevenWeilArchimedean
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The two archimedean kernels obtained by summing the Gamma reciprocals -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilGammaKernels

open Real Set Filter MeasureTheory
open ElevenWeilArchimedean ElevenWeilAutocorrelation
open scoped Topology

/-- The summed kernel for ψ(s/m), after changing the variable in the constant reciprocals. -/
def placeKernel (m H x : ℝ) : ℝ :=
  m * (Real.exp (-m*x) - H / Real.cosh (x/2) * Real.exp (-x/2)) / (1-Real.exp (-m*x))

private def logistic (x : ℝ) := Real.exp (-x)/(1+Real.exp (-x))
private def logisticDensity (x : ℝ) := 2*Real.exp (-x)/(1+Real.exp (-x))^2

private theorem exp_limit : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

private theorem logistic_mass : IntegrableOn logistic (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, logistic x) = Real.log 2 := by
  let g := fun x : ℝ => -Real.log (1+Real.exp (-x))
  have hd (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt g (logistic x) x := by
    have h := ((((hasDerivAt_id x).neg.exp).const_add 1).log (by positivity)).neg
    convert h using 1
    · rfl
    · dsimp [logistic]
      ring
  have hp (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : 0 ≤ logistic x := by unfold logistic; positivity
  have ht : Tendsto g atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ => 1+Real.exp (-x)) atTop (𝓝 1) := by
      simpa using exp_limit.const_add 1
    simpa [g] using ((Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp h₁).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, by
    have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht
    norm_num [g] at he
    exact he⟩

private theorem density_mass : IntegrableOn logisticDensity (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, logisticDensity x) = 1 := by
  let g := fun x : ℝ => 2/(1+Real.exp (-x))
  have hd (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt g (logisticDensity x) x := by
    have h := (hasDerivAt_const x (2:ℝ)).div (((hasDerivAt_id x).neg.exp).const_add 1) (by positivity)
    convert h using 1
    · rfl
    · dsimp [logisticDensity]
      ring
  have hp (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : 0 ≤ logisticDensity x := by unfold logisticDensity; positivity
  have ht : Tendsto g atTop (𝓝 2) := by
    have h₁ : Tendsto (fun x : ℝ => 1+Real.exp (-x)) atTop (𝓝 1) := by
      simpa using exp_limit.const_add 1
    have ht := (tendsto_const_nhds (x := (2:ℝ))).div h₁ (by norm_num)
    change Tendsto (fun x : ℝ => 2/(1+Real.exp (-x))) atTop (𝓝 (2/1)) at ht
    simpa [g] using ht
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, by
    have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht
    norm_num [g] at he
    exact he⟩

private theorem kernel_forms (H : ℝ) {x : ℝ} (hx : 0 < x) :
    placeKernel 1 H x = -logistic x + (1-H)/Real.sinh x ∧
    placeKernel 2 H x = -2*logistic x - logisticDensity x + (1-H)/Real.sinh x +
      (1-H)/(2*Real.cosh (x/2)^2) := by
  let v := Real.exp (-x/2)
  have hv : 0 < v := Real.exp_pos _
  have hv1 : v < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : Real.exp (-x) = v^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-2*x) = v^4 := by
    rw [show -2*x = -x + -x by ring, Real.exp_add, h2]
    ring
  have hi : Real.exp x = (v^2)⁻¹ := by rw [← h2, Real.exp_neg, inv_inv]
  have hh : Real.cosh (x/2) = (v⁻¹+v)/2 := by
    rw [Real.cosh_eq, show -(x/2) = -x/2 by ring]
    change (Real.exp (x/2) + v)/2 = (v⁻¹+v)/2
    rw [show Real.exp (x/2) = v⁻¹ by
      unfold v
      rw [← Real.exp_neg, neg_div, neg_neg]]
  have hs : Real.sinh x = ((v^2)⁻¹-v^2)/2 := by rw [Real.sinh_eq, hi, h2]
  have hden2 : 0 < 1-v^2 := by nlinarith [sq_lt_sq' (by linarith : -(1:ℝ) < v) hv1]
  have hden4 : 0 < 1-v^4 := by nlinarith [mul_pos hden2 (show 0 < 1+v^2 by positivity)]
  have hdiff : 0 < (v^2)⁻¹-v^2 := by
    have hvinv : 1 < (v^2)⁻¹ := one_lt_inv₀ (by positivity) |>.mpr (by linarith)
    linarith
  unfold placeKernel logistic logisticDensity
  simp only [neg_one_mul, h4, h2, hh, hs, one_mul, show Real.exp (-x/2) = v from rfl]
  constructor <;> field_simp [ne_of_gt hv, ne_of_gt hden2, ne_of_gt hden4, ne_of_gt hdiff] <;> ring

/-- The cancellation at zero leaves an absolutely integrable kernel for each kind of place. -/
theorem place_integrable {B : ℝ} (hB : 0 < B) {m : ℝ} (hm : m = 1 ∨ m = 2) :
    IntegrableOn (fun x => placeKernel m (scaledKernel B x) x) (Ioi 0) := by
  rcases hm with rfl | rfl
  · exact (logistic_mass.1.neg.add (sinh_loss hB).1).congr_fun
      (fun x hx => (kernel_forms _ hx).1.symm) measurableSet_Ioi
  · apply IntegrableOn.congr_fun
      ((((logistic_mass.1.const_mul (-2)).sub density_mass.1).add (sinh_loss hB).1).add (cosh_loss hB).1)
      (fun x hx => (kernel_forms _ hx).2.symm) measurableSet_Ioi

/-- Integral of the summed complex-place kernel. The constant contribution is −log 2. -/
theorem complex_place_integral {B : ℝ} (hB : 0 < B) :
    (∫ x : ℝ in Ioi 0, placeKernel 1 (scaledKernel B x) x) =
      -Real.log 2 + ∫ x : ℝ in Ioi 0, (1-scaledKernel B x)/Real.sinh x := by
  have hneg : IntegrableOn (fun x => -logistic x) (Ioi 0) := logistic_mass.1.neg
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => (kernel_forms _ hx).1),
    integral_add hneg (sinh_loss hB).1, integral_neg, logistic_mass.2]

/-- The real-place kernel has the additional unit constant and the cosh loss. -/
theorem real_place_integral {B : ℝ} (hB : 0 < B) :
    (∫ x : ℝ in Ioi 0, placeKernel 2 (scaledKernel B x) x) =
      -2*Real.log 2 - 1 + (∫ x : ℝ in Ioi 0, (1-scaledKernel B x)/Real.sinh x) +
        ∫ x : ℝ in Ioi 0, (1-scaledKernel B x)/(2*Real.cosh (x/2)^2) := by
  have h₁ : IntegrableOn (fun x => -2*logistic x-logisticDensity x) (Ioi 0) :=
    (logistic_mass.1.const_mul (-2)).sub density_mass.1
  have h₂ : IntegrableOn (fun x => -2*logistic x-logisticDensity x +
      (1-scaledKernel B x)/Real.sinh x) (Ioi 0) := h₁.add (sinh_loss hB).1
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => (kernel_forms _ hx).2),
    integral_add h₂ (cosh_loss hB).1, integral_add h₁ (sinh_loss hB).1,
    integral_sub (logistic_mass.1.const_mul (-2)) density_mass.1,
    integral_const_mul, logistic_mass.2, density_mass.2]

/-- For five real and ten complex places these kernels reproduce the entire signed
archimedean term of the degree-25 explicit formula, with its exact additive constants. -/
theorem signed_archimedean {B : ℝ} (hB : 0 < B) :
    5 * ((∫ x : ℝ in Ioi 0, placeKernel 2 (scaledKernel B x) x) -
      Real.eulerMascheroniConstant - Real.log π) +
    20 * ((∫ x : ℝ in Ioi 0, placeKernel 1 (scaledKernel B x) x) -
      Real.eulerMascheroniConstant - Real.log (2*π)) = -archTerm B := by
  rw [real_place_integral hB, complex_place_integral hB, archTerm,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero,
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero,
    show Real.log 4 = 2*Real.log 2 by
      rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring]
  ring

end Proofs.Beal.ElevenWeilGammaKernels
