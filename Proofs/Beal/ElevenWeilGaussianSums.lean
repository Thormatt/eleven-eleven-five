module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Absolute convergence of Gaussian translates

We bound the Gaussian pulled back by a real linear automorphism by an isotropic
Gaussian. On a fixed compact set, its integer translates are then bounded by
a constant times an exponentially decreasing function on the integer lattice.
-/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilGaussianSums

open MeasureTheory Filter Module Real
open scoped Topology

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- The Gaussian in ordinary real coordinates after the change of variables `A`. -/
def gaussian (A : V ≃L[ℝ] V) : C(ι → ℝ, ℂ) :=
  ⟨fun x ↦ (Real.exp (-Real.pi * ‖A (WithLp.toLp 2 x)‖ ^ 2) : ℂ), by fun_prop⟩

@[simp] theorem gaussian_apply (A : V ≃L[ℝ] V) (x : ι → ℝ) :
    gaussian A x = (Real.exp (-Real.pi * ‖A (WithLp.toLp 2 x)‖ ^ 2) : ℂ) := rfl

private theorem exists_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃L[ℝ] F) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b * ‖x‖^2 ≤ Real.pi * ‖T x‖^2 := by
  let D := ‖T.symm.toContinuousLinearMap‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨Real.pi / D^2, by positivity, fun x ↦ ?_⟩
  have h : ‖x‖ ≤ D * ‖T x‖ := calc
    ‖x‖ = ‖T.symm (T x)‖ := by rw [T.symm_apply_apply]
    _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T x‖ := T.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := by dsimp [D]; nlinarith [norm_nonneg (T x)]
  have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD.le (norm_nonneg _))).mpr h
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hD)]
  nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hh)]

/-- The anisotropic Gaussian is integrable for ordinary coordinate Lebesgue measure. -/
theorem gaussian_integrable (A : V ≃L[ℝ] V) : Integrable (gaussian A) := by
  obtain ⟨b, hb, h⟩ := exists_norm_bound A
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := ι) (b := (b : ℂ)) (by simpa using hb) 0 0
  have hi' := ((PiLp.volume_preserving_toLp ι).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr hi
  refine hi'.mono (gaussian A).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_apply, gaussian_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, zero_mul, add_zero,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
    Real.exp_le_exp]
  linarith [h (WithLp.toLp 2 x)]

private theorem summable_exp_intVec (a : ℝ) (ha : 0 < a) :
    Summable (fun m : ι → ℤ ↦ Real.exp (-a * ‖fun i ↦ (m i : ℝ)‖)) := by
  classical
  let b := Pi.basisFun ℝ ι
  let L := Submodule.span ℤ (Set.range b)
  let r : ℝ := -(Module.finrank ℤ L : ℝ) - 1
  have hL : Summable (fun z : L ↦ ‖z‖ ^ r) := ZLattice.summable_norm_rpow L r (by dsimp [r]; linarith)
  have hclosed : IsClosed (L : Set (ι → ℝ)) := L.toAddSubgroup.isClosed_of_discreteTopology
  have ht : Tendsto (fun z : L ↦ ‖z‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding (e := ((↑) : L → ι → ℝ))
      hclosed.isClosedEmbedding_subtypeVal
  have he : Summable (fun z : L ↦ Real.exp (-a * ‖z‖)) := by
    apply Summable.of_norm_bounded_eventually hL
    filter_upwards [ht.eventually ((isLittleO_exp_neg_mul_rpow_atTop ha r).bound zero_lt_one)]
      with z hz
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hz
  let j : (ι → ℤ) → L := fun m ↦ ⟨fun i ↦ (m i : ℝ), by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    exact fun i ↦ ⟨m i, by simp [b]⟩⟩
  apply he.comp_injective (i := j)
  intro m n h
  funext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun z : L ↦ z.val i) h)

/-- Integer translates are absolutely summable in the uniform norm on every compact set. -/
theorem gaussian_locallySummable (A : V ≃L[ℝ] V) (K : TopologicalSpace.Compacts (ι → ℝ)) :
    Summable (fun m : ι → ℤ ↦ ‖((gaussian A).comp
      (ContinuousMap.addRight (fun i ↦ (m i : ℝ)))).restrict K‖) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.trans A
  obtain ⟨b, hb, hT⟩ := exists_norm_bound T
  obtain ⟨R, hR⟩ := K.isCompact.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine Summable.of_norm_bounded ((summable_exp_intVec (ι := ι) b hb).mul_left
    (Real.exp (b*(R+1)))) fun m ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _), ContinuousMap.norm_le _ (by positivity)]
  intro x
  let z : ι → ℝ := fun i ↦ (m i : ℝ)
  change ‖gaussian A ((x : ι → ℝ) + z)‖ ≤ _
  rw [gaussian_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, Real.exp_le_exp]
  have hz : ‖z‖ ≤ R + ‖(x : ι → ℝ) + z‖ := calc
    ‖z‖ = ‖(x.val + z) - x.val‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖x.val + z‖ + ‖x.val‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [show ‖x.val‖ ≤ R from hR x.val x.prop]
  have h := hT (x.val + z)
  change b * ‖x.val + z‖ ^ 2 ≤ Real.pi * ‖A (WithLp.toLp 2 (x.val + z))‖ ^ 2 at h
  change -Real.pi * ‖A (WithLp.toLp 2 (x.val + z))‖ ^ 2 ≤ b * (R+1) + -b * ‖z‖
  nlinarith [mul_nonneg hb.le (sq_nonneg (‖x.val + z‖ - 1/2)),
    mul_nonneg hb.le (sub_nonneg.mpr hz)]

/-- Absolute convergence of the Gaussian lattice sum evaluated at the origin. -/
theorem gaussian_summable (A : V ≃L[ℝ] V) :
    Summable (fun m : ι → ℤ ↦ gaussian A (fun i ↦ (m i : ℝ))) := by
  let K : TopologicalSpace.Compacts (ι → ℝ) := ⟨{0}, isCompact_singleton⟩
  refine Summable.of_norm_bounded (gaussian_locallySummable A K) fun m ↦ ?_
  have h := ContinuousMap.norm_coe_le_norm
    (((gaussian A).comp (ContinuousMap.addRight (fun i ↦ (m i : ℝ)))).restrict K)
    (⟨0, Set.mem_singleton _⟩ : K)
  change ‖gaussian A ((0 : ι → ℝ) + (fun i ↦ (m i : ℝ)))‖ ≤ _ at h
  rwa [zero_add] at h

end Proofs.Beal.ElevenWeilGaussianSums
