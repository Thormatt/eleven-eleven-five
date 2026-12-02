module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Norm-one scale parameters and the unit lattice at the infinite places -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilUnitParameters

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Complete the coordinates of the unit hyperplane by imposing sum zero. -/
def fullLog (z : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w = w₀ then -∑ i, z i else z ⟨w, h⟩

theorem sum_fullLog (z : logSpace K) : ∑ w, fullLog z w = 0 := by
  have hf (i : {w : InfinitePlace K // w ≠ w₀}) : fullLog z i.val = z i := dite_eq_right i.property
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  simp_rw [hf]
  simp [fullLog]

theorem fullLog_add (z z' : logSpace K) (w : InfinitePlace K) :
    fullLog (z + z') w = fullLog z w + fullLog z' w := by
  by_cases h : w = w₀ <;> simp [fullLog, h, Finset.sum_add_distrib, add_comm]

theorem fullLog_unit (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    fullLog (logEmbedding K (Additive.ofMul u)) w = w.mult * Real.log (w (u : K)) := by
  by_cases h : w = w₀
  · subst w
    rw [fullLog, dite_eq_left rfl, sum_logEmbedding_component]
    ring
  · simp [fullLog, h]

/-- These positive scalings have weighted product one. -/
def normalizedScale (z : logSpace K) (w : InfinitePlace K) : ℝ :=
  Real.exp (fullLog z w / w.mult)

theorem continuous_fullLog (w : InfinitePlace K) : Continuous (fun z : logSpace K => fullLog z w) := by
  by_cases h : w = w₀ <;> simp only [fullLog, h, dite_true, dite_false] <;> fun_prop

theorem continuous_normalizedScale (w : InfinitePlace K) :
    Continuous (fun z : logSpace K => normalizedScale z w) :=
  ((continuous_fullLog w).div_const _).rexp

theorem normalizedScale_pos (z : logSpace K) (w : InfinitePlace K) :
    0 < normalizedScale z w := Real.exp_pos _

/-- Compact sets of unit parameters have a common positive lower bound at every place. -/
theorem exists_lower_normalizedScale {S : Set (logSpace K)} (hS : IsCompact S) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ S, ∀ w, a ≤ normalizedScale z w := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have each (w : InfinitePlace K) :
      ∃ a : ℝ, 0 < a ∧ ∀ z ∈ S, a ≤ normalizedScale z w := by
    obtain ⟨z, _, hz⟩ := hS.exists_isMinOn hne (continuous_normalizedScale w).continuousOn
    exact ⟨_, normalizedScale_pos z w, fun y hy => hz hy⟩
  choose a ha hbound using each
  let vals := Finset.univ.image a
  have hn : vals.Nonempty := Finset.univ_nonempty.image a
  refine ⟨vals.min' hn, ?_, fun z hz w => ?_⟩
  · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vals.min'_mem hn)
    rw [← hw]
    exact ha w
  · exact (vals.min'_le _ (Finset.mem_image_of_mem a (Finset.mem_univ w))).trans (hbound w z hz)

theorem normalizedScale_add (z z' : logSpace K) (w : InfinitePlace K) :
    normalizedScale (z + z') w = normalizedScale z w * normalizedScale z' w := by
  rw [normalizedScale, fullLog_add, add_div, Real.exp_add]
  rfl

theorem normalizedScale_neg (z : logSpace K) (w : InfinitePlace K) :
    normalizedScale (-z) w = (normalizedScale z w)⁻¹ := by
  have hz : fullLog (-z) w = -fullLog z w := by
    by_cases h : w = w₀ <;> simp [fullLog, h]
  simp only [normalizedScale, hz, neg_div, Real.exp_neg]

theorem normalizedScale_unit (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    normalizedScale (logEmbedding K (Additive.ofMul u)) w = w (u : K) := by
  have hm : (w.mult : ℝ) ≠ 0 := by exact_mod_cast (mult_ne_zero (w := w))
  rw [normalizedScale, fullLog_unit, mul_div_cancel_left₀ _ hm, Real.exp_log]
  exact pos_iff.mpr (by simp)

theorem prod_normalizedScale (z : logSpace K) :
    ∏ w : InfinitePlace K, normalizedScale z w ^ w.mult = 1 := by
  have hf (w : InfinitePlace K) : normalizedScale z w ^ w.mult = Real.exp (fullLog z w) := by
    have hm : (w.mult : ℝ) ≠ 0 := by exact_mod_cast (mult_ne_zero (w := w))
    rw [normalizedScale, ← Real.exp_nat_mul]
    congr 1
    field_simp
  simp_rw [hf]
  rw [← Real.exp_sum, sum_fullLog, Real.exp_zero]

/-- A common radial factor is counted with total exponent [K:ℚ]. -/
theorem prod_radial_scale (r : ℝ) (z : logSpace K) :
    ∏ w : InfinitePlace K, (r * normalizedScale z w) ^ w.mult = r ^ Module.finrank ℚ K := by
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, prod_normalizedScale, mul_one, Finset.prod_pow_eq_pow_sum,
    sum_mult_eq]

end Proofs.Beal.ElevenWeilUnitParameters
