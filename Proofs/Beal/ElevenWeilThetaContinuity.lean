module

public import Proofs.Beal.ElevenWeilIdealDecay
public import Proofs.Beal.ElevenWeilThetaUnits
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Continuity of the ideal theta kernel at positive radii -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilThetaContinuity

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open ElevenWeilPlaceScaling ElevenWeilUnitParameters ElevenWeilThetaUnits ElevenWeilIdealDecay
open scoped Classical nonZeroDivisors Topology

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-- Remove the constant Gaussian at the zero element of the ideal. -/
theorem thetaLog_eq_one_add {r : ℝ} (hr : 0 < r) (z : logSpace K) :
    thetaLog I.val r z = 1 + ∑' x : {x : I.val // (x : K) ≠ 0},
      placeGaussian (fun w => r * normalizedScale z w) (x.val : K) := by
  let f (x : I.val) := placeGaussian (fun w => r * normalizedScale z w) (x : K)
  let Z : Set I.val := {x | (x : K) = 0}
  let zI : I.val := ⟨0, I.val.zero_mem⟩
  let _ : Unique Z := { default := ⟨zI, rfl⟩, uniq := fun x => Subtype.ext (Subtype.ext x.property) }
  have he (x : Z) : f x = 1 := by
    change placeGaussian _ (x.val : K) = 1
    rw [show (x.val : K) = 0 from x.property]
    simp [placeGaussian]
  have hzero : HasSum (fun x : Z => f x) 1 := by
    simpa only [he (default : Z)] using hasSum_unique (fun x : Z => f x)
  have hrest : Summable (fun x : ↑(Zᶜ) => f x) := summable_nonzero_theta I z hr
  exact (hzero.add_compl hrest.hasSum).tsum_eq

private theorem normalizedScale_zero (w : InfinitePlace K) :
    normalizedScale (0 : logSpace K) w = 1 := by
  obtain h | h := eq_or_ne w w₀ <;> simp [normalizedScale, fullLog, h]

private theorem gaussian_antitone {a b : InfinitePlace K → ℝ} (ha : ∀ w, 0 ≤ a w)
    (hab : ∀ w, a w ≤ b w) (x : K) : placeGaussian b x ≤ placeGaussian a x := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg (ha w) (apply_nonneg w x))
    (mul_le_mul_of_nonneg_right (hab w) (apply_nonneg w x)) 2

attribute [local fun_prop] continuous_normalizedScale

/-- The sum over nonzero ideal elements varies continuously in both the radius and the shape. -/
theorem continuousOn_nonzero_theta :
    ContinuousOn (fun p : ℝ × logSpace K =>
      ∑' x : {x : I.val // (x : K) ≠ 0},
        placeGaussian (fun w => p.1 * normalizedScale p.2 w) (x.val : K))
      {p | 0 < p.1} := by
  intro p hp
  obtain ⟨T, hT, hpT, hpos⟩ := exists_compact_subset
    (isOpen_lt (g := fun p : ℝ × logSpace K => p.1) continuous_const continuous_fst) hp
  have hpT' := Set.mem_of_mem_of_subset hpT interior_subset
  obtain ⟨p₀, hp₀, hmin⟩ := hT.exists_isMinOn ⟨p, hpT'⟩ continuous_fst.continuousOn
  obtain ⟨a, ha, hscale⟩ := exists_lower_normalizedScale (hT.image continuous_snd)
  have hc : 0 < p₀.1 * a := mul_pos (hpos hp₀) ha
  let f (x : {x : I.val // (x : K) ≠ 0}) (y : ℝ × logSpace K) :=
    placeGaussian (fun w => y.1 * normalizedScale y.2 w) (x.val : K)
  have hcont (x) : Continuous (f x) := by
    dsimp [f, placeGaussian]
    fun_prop
  have hdom (x) (y : ℝ × logSpace K) (hy : y ∈ T) : ‖f x y‖ ≤ f x (p₀.1 * a, 0) := by
    have hnonneg : 0 ≤ f x y := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    apply gaussian_antitone
    · intro w
      simp [normalizedScale_zero, hc.le]
    · intro w
      simp only [normalizedScale_zero, mul_one]
      exact mul_le_mul (hmin hy) (hscale y.2 ⟨y, hy, rfl⟩ w) ha.le (hpos hy).le
  have H := continuousOn_tsum (fun x => (hcont x).continuousOn)
    (show Summable (fun x => f x (p₀.1 * a, 0)) from summable_nonzero_theta I 0 hc) hdom
  exact (H.continuousAt (mem_interior_iff_mem_nhds.mp hpT)).continuousWithinAt

/-- The full ideal theta series is jointly continuous on the positive radial half-space. -/
theorem continuousOn_thetaLog : ContinuousOn
    (fun p : ℝ × logSpace K => thetaLog I.val p.1 p.2) {p | 0 < p.1} := by
  exact (continuousOn_const.add (continuousOn_nonzero_theta I)).congr
    (fun p hp => thetaLog_eq_one_add I hp p.2)

end Proofs.Beal.ElevenWeilThetaContinuity
