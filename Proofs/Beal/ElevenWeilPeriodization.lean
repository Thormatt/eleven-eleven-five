module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.Ring

/-! # Poisson summation for the coordinate integer lattice -/

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators

noncomputable section

namespace Proofs.Beal.ElevenWeilPeriodization

variable {ι : Type*} [Fintype ι]

/-- Embed an integer vector in the real coordinate space. -/
def intVec (m : ι → ℤ) : ι → ℝ := fun i => (m i : ℝ)

/-- Uniform absolute summability of translates on every compact set. -/
def LocallySummableTranslates (f : C(ι → ℝ, ℂ)) : Prop :=
  ∀ K : Compacts (ι → ℝ), Summable fun m : ι → ℤ =>
    ‖(f.comp (ContinuousMap.addRight (intVec m))).restrict K‖

/-- The coordinatewise quotient map to the torus of period one. -/
def torusMk (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

omit [Fintype ι] in
theorem torusMk_openQuotient :
    IsOpenQuotientMap (torusMk (ι := ι)) :=
  IsOpenQuotientMap.piMap fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk

omit [Fintype ι] in
private theorem torusMk_shift (x : ι → ℝ) (m : ι → ℤ) :
    torusMk (x + intVec m) = torusMk x := by
  funext i
  change ((x i + (m i : ℝ) : ℝ) : UnitAddCircle) = _
  rw [QuotientAddGroup.mk_add]
  suffices h : ((m i : ℝ) : UnitAddCircle) = 0 by simp [h, torusMk]
  apply (QuotientAddGroup.eq_zero_iff _).2
  exact ⟨m i, by simp⟩

omit [Fintype ι] in
private theorem exists_shift_of_torusMk_eq {x y : ι → ℝ} (h : torusMk x = torusMk y) :
    ∃ m : ι → ℤ, x + intVec m = y := by
  have hi (i : ι) : ∃ n : ℤ, x i + (n : ℝ) = y i := by
    obtain ⟨z, ⟨n, hn⟩, hz⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp (congrFun h i)
    exact ⟨n, by simpa [← hn] using hz⟩
  choose m hm using hi
  exact ⟨m, funext hm⟩

/-- The periodic sum pulled back to real coordinate space. -/
def shiftSum (f : C(ι → ℝ, ℂ)) : C(ι → ℝ, ℂ) :=
  ∑' m : ι → ℤ, f.comp (ContinuousMap.addRight (intVec m))

private theorem shiftSum_apply {f : C(ι → ℝ, ℂ)} (h : LocallySummableTranslates f)
    (x : ι → ℝ) : shiftSum f x = ∑' m : ι → ℤ, f (x + intVec m) := by
  exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm h) x).symm

private theorem shiftSum_congr {f : C(ι → ℝ, ℂ)} (hf : LocallySummableTranslates f)
    {x y : ι → ℝ} (h : torusMk x = torusMk y) : shiftSum f x = shiftSum f y := by
  obtain ⟨n, rfl⟩ := exists_shift_of_torusMk_eq h
  simp only [shiftSum_apply hf]
  convert ((Equiv.addLeft n).tsum_eq (fun m => f (x + intVec m))).symm using 1
  congr 1
  funext m
  congr 1
  funext i
  simp [intVec, add_assoc]

/-- The continuous periodic sum on the torus. -/
def periodization (f : C(ι → ℝ, ℂ)) (h : LocallySummableTranslates f) :
    C(UnitAddTorus ι, ℂ) where
  toFun t := shiftSum f (torusMk_openQuotient.surjective.hasRightInverse.choose t)
  continuous_toFun := by
    rw [← torusMk_openQuotient.continuous_comp_iff]
    convert (shiftSum f).continuous using 1
    funext x
    exact shiftSum_congr h (torusMk_openQuotient.surjective.hasRightInverse.choose_spec _)

theorem periodization_apply (f : C(ι → ℝ, ℂ)) (h : LocallySummableTranslates f) (x : ι → ℝ) :
    periodization f h (torusMk x) = ∑' m : ι → ℤ, f (x + intVec m) := by
  refine (shiftSum_congr h ?_).trans (shiftSum_apply h x)
  exact torusMk_openQuotient.surjective.hasRightInverse.choose_spec _

/-- The ordinary Euclidean character integral, in real coordinates with product volume. -/
def characterIntegral (f : (ι → ℝ) → ℂ) (a : ι → ℤ) : ℂ :=
  ∫ x, Complex.exp (↑(-(2 * Real.pi * ∑ i, x i * (a i : ℝ))) * Complex.I) * f x

private theorem mFourier_torusMk (a : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier (-a) (torusMk x) =
      Complex.exp (↑(-(2 * Real.pi * ∑ i, x i * (a i : ℝ))) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, torusMk, fourier_coe_apply,
    Complex.ofReal_one, div_one, Int.cast_neg, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def cube : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}

private def cell (m : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, x i - (m i : ℝ) ∈ Ioc 0 1}

private theorem cell_measurable (m : ι → ℤ) : MeasurableSet (cell m) := by
  unfold cell
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage ((measurable_pi_apply i).sub_const _)

omit [Fintype ι] in
private theorem unique_cell (x : ι → ℝ) : ∃! m : ι → ℤ, x ∈ cell m := by
  have hi (i : ι) : ∃! n : ℤ, x i - (n : ℝ) ∈ Ioc 0 1 := by
    simpa [zsmul_eq_mul] using (existsUnique_sub_zsmul_mem_Ioc (zero_lt_one : (0 : ℝ) < 1) (x i) 0)
  refine ⟨fun i => (hi i).choose, fun i => (hi i).choose_spec.1, ?_⟩
  exact fun m hm => funext fun i => (hi i).choose_spec.2 _ (hm i)

private theorem hasSum_integral_translates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : (ι → ℝ) → E} (hg : Integrable g) :
    HasSum (fun m : ι → ℤ => ∫ x in cube, g (x + intVec m)) (∫ x, g x) := by
  classical
  have hun : (⋃ m : ι → ℤ, cell m) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (unique_cell x).exists
  have hd : Pairwise (Function.onFun Disjoint (cell (ι := ι))) := by
    intro m n hmn
    exact Set.disjoint_left.mpr fun x hx hy => hmn ((unique_cell x).unique hx hy)
  have hs := hasSum_integral_iUnion cell_measurable hd (hg.integrableOn (s := ⋃ m, cell m))
  rw [hun, setIntegral_univ] at hs
  convert hs using 1
  funext m
  have hpre : (fun x : ι → ℝ => x + intVec m) ⁻¹' cell m = cube := by
    ext x
    simp [cell, cube, intVec]
  have hpres := measurePreserving_add_right (volume : Measure (ι → ℝ)) (intVec m)
  simpa only [hpre] using hpres.setIntegral_preimage_emb
    (Homeomorph.addRight (intVec m)).measurableEmbedding g (cell m)

/-- Unfold a periodized integral by partitioning the coordinate space into half-open cubes. -/
private theorem integral_sum_translates {g : (ι → ℝ) → ℂ} (hg : Integrable g) :
    (∫ x in cube, ∑' m : ι → ℤ, g (x + intVec m)) = ∫ x, g x := by
  classical
  rw [← (hasSum_integral_translates hg).tsum_eq]
  exact (integral_tsum_of_summable_integral_norm
    (fun m => (hg.comp_add_right (intVec m)).integrableOn)
    (hasSum_integral_translates hg.norm).summable).symm

/-- Every Fourier coefficient is the corresponding ordinary Euclidean character integral. -/
theorem mFourierCoeff_periodization (f : C(ι → ℝ, ℂ)) (h : LocallySummableTranslates f)
    (hint : Integrable f) (a : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (periodization f h) a = characterIntegral f a := by
  classical
  let g : (ι → ℝ) → ℂ := fun x => UnitAddTorus.mFourier (-a) (torusMk x) * f x
  have hg : Integrable g := by
    apply hint.bdd_mul (c := 1)
    · exact ((UnitAddTorus.mFourier (-a)).continuous.comp torusMk_openQuotient.continuous).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x =>
        ((UnitAddTorus.mFourier (-a)).norm_coe_le_norm _).trans_eq UnitAddTorus.mFourier_norm
  calc
    _ = ∫ x in cube, UnitAddTorus.mFourier (-a) (torusMk x) * periodization f h (torusMk x) := by
      exact (UnitAddTorus.mFourierCoeff_eq_integral (periodization f h) a 0).trans (by
        congr 1
        ext x
        simp [cube])
    _ = ∫ x in cube, ∑' m : ι → ℤ, g (x + intVec m) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      intro x _
      change UnitAddTorus.mFourier (-a) (torusMk x) * periodization f h (torusMk x) = _
      rw [periodization_apply f h x, ← tsum_mul_left]
      exact tsum_congr fun m => by simp [g, torusMk_shift]
    _ = ∫ x, g x := integral_sum_translates hg
    _ = characterIntegral f a := by simp only [g, mFourier_torusMk, characterIntegral]

/-- Coordinate Poisson summation at the origin. -/
theorem tsum_eq_tsum_characterIntegral (f : C(ι → ℝ, ℂ)) (h : LocallySummableTranslates f)
    (hint : Integrable f) (hcoeff : Summable (characterIntegral f)) :
    (∑' m : ι → ℤ, f (intVec m)) = ∑' a : ι → ℤ, characterIntegral f a := by
  have hc : Summable (UnitAddTorus.mFourierCoeff (periodization f h)) := by
    simpa only [funext (mFourierCoeff_periodization f h hint)] using hcoeff
  have hs := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hc (torusMk (0 : ι → ℝ))).tsum_eq
  simpa [mFourierCoeff_periodization f h hint, periodization_apply, UnitAddTorus.mFourier, torusMk,
    fourier_coe_apply] using hs.symm

end Proofs.Beal.ElevenWeilPeriodization
