module

public import Proofs.Beal.ElevenWeilThetaContinuity
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrating the fractional-ideal theta kernel over logarithmic shapes -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilThetaAverage

open NumberField NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open ElevenWeilThetaUnits ElevenWeilIdealDecay ElevenWeilThetaContinuity ElevenWeilPlaceScaling
open MeasureTheory Filter Asymptotics Set
open scoped Classical nonZeroDivisors Topology

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (μ : Measure (logSpace K)) [IsFiniteMeasure μ]
variable (φ : logSpace K → logSpace K) (hφ : Continuous φ)
variable {S : Set (logSpace K)} (hS : IsCompact S) (hsupp : ∀ᵐ z ∂μ, φ z ∈ S)

/-- The unnormalized integral. Its constant term is the total mass of the shape measure. -/
def average (r : ℝ) : ℝ := ∫ z, thetaLog I.val r (φ z) ∂μ

include hφ in
private theorem continuous_shape {r : ℝ} (hr : 0 < r) :
    Continuous (fun z => thetaLog I.val r (φ z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have ht := (continuousOn_thetaLog I).continuousAt
    (x := (r, φ z)) (isOpen_lt continuous_const continuous_fst |>.mem_nhds hr)
  exact ht.comp (f := fun y : logSpace K => (r, φ y)) (continuousAt_const.prodMk hφ.continuousAt)

private theorem continuous_radius (z : logSpace K) :
    ContinuousOn (fun r => thetaLog I.val r z) (Ioi (0 : ℝ)) :=
  fun r hr => by
    have ht := (continuousOn_thetaLog I).continuousAt
      (x := (r, z)) (isOpen_lt continuous_const continuous_fst |>.mem_nhds hr)
    exact (ht.comp (f := fun t : ℝ => (t, z)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

include hφ hS hsupp

/-- The average is continuous at all positive radii. Compactness supplies a local uniform
bound for dominated convergence, including when the shape map reflects the domain. -/
theorem continuousOn_average : ContinuousOn (average I μ φ) (Ioi 0) := by
  intro r hr
  have hr0 : 0 < r := hr
  let J := Icc (r/2) (r+1)
  let T := J ×ˢ S
  have hpos {p : ℝ × logSpace K} (hp : p ∈ T) : 0 < p.1 := by
    have hl : r/2 ≤ p.1 := hp.1.1
    linarith
  have hc := ((continuousOn_thetaLog I).mono (fun _ hp => hpos hp)).norm
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod hS).image_of_continuousOn hc).bddAbove
  have hJ : J ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [hJ] with t ht
    have hl : r/2 ≤ t := ht.1
    exact (continuous_shape I φ hφ (by linarith)).aestronglyMeasurable
  · filter_upwards [hJ] with t ht
    filter_upwards [hsupp] with z hz
    exact hC ⟨(t, φ z), ⟨ht, hz⟩, rfl⟩
  · exact integrable_const _
  · exact Eventually.of_forall fun z => (continuous_radius I (φ z)).continuousAt (isOpen_Ioi.mem_nhds hr)

/-- The inverse-power bound survives integration with a constant independent of the radius. -/
theorem average_sub_mass_bound (k : ℕ) (hk : Module.finrank ℤ (idealLattice K I) < 2*k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      ‖average I μ φ r - μ.real univ‖ ≤ C * r⁻¹^(2*k) := by
  obtain ⟨C, hC, H⟩ := nonzero_theta_uniform_bound I hS k hk
  refine ⟨C * μ.real univ, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro r hr
  let F := fun z => thetaLog I.val r (φ z) - 1
  have hbound : ∀ᵐ z ∂μ, ‖F z‖ ≤ C * r⁻¹^(2*k) := by
    filter_upwards [hsupp] with z hz
    change ‖thetaLog I.val r (φ z) - 1‖ ≤ _
    rw [thetaLog_eq_one_add I hr, add_sub_cancel_left, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg (fun _ => show 0 ≤ placeGaussian _ _ from (Real.exp_pos _).le))]
    exact H _ hz r hr
  have hF : Integrable F μ := (integrable_const _).mono'
    ((continuous_shape I φ hφ hr).sub continuous_const).aestronglyMeasurable hbound
  have hθ : Integrable (fun z => thetaLog I.val r (φ z)) μ := by
    have h := hF.add (integrable_const (μ := μ) (1 : ℝ))
    have he : (fun z => thetaLog I.val r (φ z)) = F + (fun _ => (1 : ℝ)) := by
      ext z
      exact (sub_add_cancel _ _).symm
    rw [he]
    exact h
  have heq : average I μ φ r - μ.real univ = ∫ z, F z ∂μ := by
    simp [F, average, integral_sub hθ (integrable_const _)]
  rw [heq]
  exact (norm_integral_le_of_norm_le_const hbound).trans_eq (by ring)

/-- The shape-average minus its constant term decays faster than any real power. -/
theorem average_sub_mass_isBigO (b : ℝ) :
    (fun r => average I μ φ r - μ.real univ) =O[atTop] (fun r : ℝ => r ^ b) := by
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (-b)
  let k := max m (Module.finrank ℤ (idealLattice K I) + 1)
  have hk : Module.finrank ℤ (idealLattice K I) < 2*k := by dsimp [k]; omega
  have hmk : m ≤ 2*k := by dsimp [k]; omega
  have hcast : (m : ℝ) ≤ (2*k : ℕ) := by exact_mod_cast hmk
  obtain ⟨C, hC, H⟩ := average_sub_mass_bound I μ φ hφ hS hsupp k hk
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp : r⁻¹^(2*k) ≤ r^b := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
    apply Real.rpow_le_rpow_of_exponent_le hr
    linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0.le _)] using
    (H r hr0).trans (mul_le_mul_of_nonneg_left hp hC)

end Proofs.Beal.ElevenWeilThetaAverage
