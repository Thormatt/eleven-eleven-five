module

public import Proofs.Beal.ElevenWeilDigammaSeries
public import Proofs.Beal.ElevenWeilTestDecay
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integration of the digamma series against the actual right-line test -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilDigammaIntegral

open Complex Real Set Filter MeasureTheory ElevenWeilTestDecay ElevenWeilTestFourier
open ElevenWeilStrip ElevenWeilTestSmooth ElevenWeilAutocorrelation ElevenWeilDigammaSeries

def rightTest (B u : ℝ) := compactTransform (scaledKernel B) (2*B) (line 2 u)
def diffTerm (n : ℕ) (s : ℂ) := (1+(n:ℂ))⁻¹-(s+n)⁻¹
private def bound (n : ℕ) : ℝ := 1/((n:ℝ)+1)^2

private theorem bound_summable : Summable bound := by
  change Summable (fun n : ℕ => 1/((n:ℝ)+1)^2)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2))

private theorem diff_le (n : ℕ) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖diffTerm n z‖ ≤ bound n * ‖z-1‖ := by
  have h₁ : 0 < (n:ℝ)+1 := by positivity
  have hl : (n:ℝ)+1 ≤ ‖z+(n:ℂ)‖ :=
    le_trans (by simp; linarith) (Complex.re_le_norm _)
  have hn : ‖1+(n:ℂ)‖ = (n:ℝ)+1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), add_comm]
  have hne₁ : (1+(n:ℂ)) ≠ 0 := norm_pos_iff.mp (hn.symm ▸ h₁)
  have hne₂ : z+(n:ℂ) ≠ 0 := norm_pos_iff.mp (h₁.trans_le hl)
  have he : diffTerm n z = (z-1)/((1+(n:ℂ))*(z+n)) := by
    unfold diffTerm
    field_simp
    ring
  rw [he, norm_div, norm_mul, hn, bound, one_div, mul_comm (((n:ℝ)+1)^2)⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left hl h₁.le)

private theorem test_cont (B : ℝ) : Continuous (rightTest B) :=
  (compactTransform_differentiable (scaledKernel_contDiff_four B).continuous _).continuous.comp
    (show Continuous (line 2) by unfold line; fun_prop)

/-- A first absolute frequency moment is integrable on the right line. -/
theorem first_moment {B : ℝ} (hB : 0 < B) :
    Integrable (fun u : ℝ => (1+|u|)*‖rightTest B u‖) := by
  obtain ⟨C,hC⟩ := uniform_fourth_order hB
  have hmaj := integrable_inv_one_add_sq.const_mul (4*C)
  apply hmaj.mono' ((continuous_const.add continuous_abs).mul (test_cont B).norm).aestronglyMeasurable
  filter_upwards with u
  change ‖(1+|u|)*‖rightTest B u‖‖ ≤ (4*C)*(1+u^2)⁻¹
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+|u|)*‖rightTest B u‖)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hp : (1+u^2)*(1+|u|) ≤ 4*(1+|u|^4) := by
    rw [← sq_abs u]
    nlinarith [sq_nonneg (|u|-1), sq_nonneg (|u|^2-1), sq_nonneg (|u|^2-|u|)]
  have htest := hC 2 (by constructor <;> norm_num) u
  change (1+|u|^4)*‖rightTest B u‖ ≤ C at htest
  calc
    _ = ((1+u^2)*(1+|u|))*‖rightTest B u‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by linarith [htest])

private theorem argument_bound {m : ℝ} (hm : 1 ≤ m) (u : ℝ) :
    ‖line 2 u / m - 1‖ ≤ (3+2*π)*(1+|u|) := by
  have h₀ : 0 ≤ m := by linarith
  have hs : ‖line 2 u‖ ≤ 2+2*π*|u| := by
    unfold line
    convert norm_sub_le ((2:ℝ):ℂ) (((2*π*u:ℝ):ℂ)*I) using 1
    simp [Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  have hq := norm_sub_le (line 2 u / (m:ℂ)) 1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h₀, norm_one] at hq
  have hu := div_le_self (norm_nonneg (line 2 u)) hm
  nlinarith [abs_nonneg u, Real.pi_pos]

private theorem arg_re {m : ℝ} (hm : m = 1 ∨ m = 2) (u : ℝ) : 1 ≤ (line 2 u / m).re := by
  rcases hm with rfl | rfl <;> norm_num [line]

/-- The moment that dominates every reciprocal difference for s and s/2. -/
theorem argument_moment {B m : ℝ} (hB : 0 < B) (hm : 1 ≤ m) :
    Integrable (fun u : ℝ => ‖line 2 u/m-1‖*‖rightTest B u‖) := by
  have hc : Continuous (fun u : ℝ => ‖line 2 u/m-1‖*‖rightTest B u‖) := by
    have hφ := test_cont B
    unfold line
    fun_prop
  apply ((first_moment hB).const_mul (3+2*π)).mono' hc.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (argument_bound hm u) (norm_nonneg _)

private theorem term_meas (B m : ℝ) (n : ℕ) :
    Measurable (fun u : ℝ => diffTerm n (line 2 u/m)*rightTest B u) := by
  have hφ := (test_cont B).measurable
  unfold diffTerm line
  fun_prop

private theorem term_le (B : ℝ) {m : ℝ} (hm : m = 1 ∨ m = 2) (n : ℕ) (u : ℝ) :
    ‖diffTerm n (line 2 u/m)*rightTest B u‖ ≤
      bound n * (‖line 2 u/m-1‖*‖rightTest B u‖) := by
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (diff_le n (arg_re hm u)) (norm_nonneg _)

/-- The digamma difference times the Fourier test is absolutely integrable. -/
theorem digamma_difference_integrable {B m : ℝ} (hB : 0 < B) (hm : m = 1 ∨ m = 2) :
    Integrable (fun u : ℝ => (digamma (line 2 u/m)-digamma 1)*rightTest B u) := by
  let M := fun u : ℝ => ‖line 2 u/m-1‖*‖rightTest B u‖
  have hM : Integrable M := argument_moment hB (by rcases hm with rfl | rfl <;> norm_num)
  have hsum (u : ℝ) : HasSum (fun n => diffTerm n (line 2 u/m)*rightTest B u)
      ((digamma (line 2 u/m)-digamma 1)*rightTest B u) :=
    (digamma_hasSum (lt_of_lt_of_le zero_lt_one (arg_re hm u))).mul_right _
  apply (hM.const_mul (∑' n, bound n)).mono'
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun N => (Finset.range N).aestronglyMeasurable_fun_sum (fun n _ => (term_meas B m n).aestronglyMeasurable))
    exact Eventually.of_forall fun u => (hsum u).tendsto_sum_nat
  · exact Eventually.of_forall fun u => (hsum u).norm_le_of_bounded
      (bound_summable.hasSum.mul_right (M u)) (fun n => term_le B hm n u)

/-- Integrate the reciprocal differences absolutely on Re(s)=2, at both place scales. -/
theorem integrated_digamma_series {B m : ℝ} (hB : 0 < B) (hm : m = 1 ∨ m = 2) :
    HasSum (fun n : ℕ => ∫ u : ℝ, diffTerm n (line 2 u/m)*rightTest B u)
      (∫ u : ℝ, (digamma (line 2 u/m)-digamma 1)*rightTest B u) := by
  let M := fun u : ℝ => ‖line 2 u/m-1‖*‖rightTest B u‖
  have hM : Integrable M := argument_moment hB (by rcases hm with rfl | rfl <;> norm_num)
  apply hasSum_integral_of_dominated_convergence (fun n u => bound n*M u)
  · exact fun n => (term_meas B m n).aestronglyMeasurable
  · exact fun n => Eventually.of_forall (term_le B hm n)
  · exact Eventually.of_forall fun u => bound_summable.mul_right (M u)
  · simpa only [tsum_mul_right] using hM.const_mul (∑' n, bound n)
  · exact Eventually.of_forall fun u =>
      (digamma_hasSum (lt_of_lt_of_le zero_lt_one (arg_re hm u))).mul_right (rightTest B u)

end Proofs.Beal.ElevenWeilDigammaIntegral
