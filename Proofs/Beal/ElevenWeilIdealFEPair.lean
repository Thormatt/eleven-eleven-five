module

public import Proofs.Beal.ElevenWeilThetaAverage
public import Proofs.Beal.ElevenWeilRadialInversion
public import Proofs.Beal.ElevenWeilUnitUnfolding
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-! # The Mellin functional equation of an ideal theta kernel averaged over unit shapes -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilIdealFEPair

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory Set Asymptotics Filter
open ElevenWeilThetaAverage ElevenWeilRadialInversion ElevenWeilUnitUnfolding
open scoped Classical nonZeroDivisors Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The nonzero arithmetic dual, as a unit of the fractional-ideal monoid. -/
def dualUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (dualIdeal I) (mul_ne_zero
    (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot)) (inv_ne_zero I.ne_zero))

theorem complex_decay {f : ℝ → ℝ} {c b : ℝ}
    (h : (fun r => f r - c) =O[atTop] (fun r : ℝ => r^b)) :
    (fun r => (f r : ℂ) - (c : ℂ)) =O[atTop] (fun r : ℝ => r^b) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  refine IsBigO.of_bound C ?_
  simpa only [← Complex.ofReal_sub, Complex.norm_real] using hC

/-- The full pair attached to a genuine nonzero ideal and its different-dual. A reflected
shape on the dual side permits any finite compactly supported measure. -/
def idealPair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (μ : Measure (logSpace K)) [IsFiniteMeasure μ]
    {S : Set (logSpace K)} (hS : IsCompact S) (hsupp : ∀ᵐ z ∂μ, z ∈ S) : WeakFEPair ℂ := by
  let negS := (fun z : logSpace K => -z) '' S
  have hneg : IsCompact negS := hS.image continuous_neg
  have hmem : ∀ᵐ z ∂μ, -z ∈ negS := hsupp.mono fun z hz => ⟨z, hz, rfl⟩
  refine {
    f := fun r => (average I μ id r : ℂ)
    g := fun r => (average (dualUnit I) μ Neg.neg r : ℂ)
    k := Module.finrank ℚ K
    ε := ((idealFactor I)⁻¹ : ℝ)
    f₀ := (μ.real univ : ℝ)
    g₀ := (μ.real univ : ℝ)
    hf_int := ?_, hg_int := ?_, hk := ?_, hε := ?_, h_feq := ?_, hf_top := ?_, hg_top := ?_ }
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_average I μ id continuous_id hS hsupp)).locallyIntegrableOn measurableSet_Ioi
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_average (dualUnit I) μ Neg.neg continuous_neg hneg hmem)).locallyIntegrableOn measurableSet_Ioi
  · exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  · exact_mod_cast (inv_ne_zero (idealFactor_pos I).ne')
  · exact radial_h_feq I μ
  · exact fun b => complex_decay (average_sub_mass_isBigO I μ id continuous_id hS hsupp b)
  · exact fun b => complex_decay (average_sub_mass_isBigO (dualUnit I) μ Neg.neg continuous_neg hneg hmem b)

variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (μ : Measure (logSpace K)) [IsFiniteMeasure μ]
variable {S : Set (logSpace K)} (hS : IsCompact S) (hsupp : ∀ᵐ z ∂μ, z ∈ S)

/-- In its half-plane of convergence the continued kernel agrees with the radial Mellin
transform after removing the mass of the averaging domain. -/
theorem hasMellin_average {s : ℂ} (hs : (Module.finrank ℚ K : ℝ) < s.re) :
    HasMellin (fun r => (average I μ id r : ℂ) - (μ.real univ : ℂ))
      s ((idealPair I μ hS hsupp).Λ s) :=
  (idealPair I μ hS hsupp).hasMellin hs

/-- Reflection of the radial Mellin variable exchanges the ideal and its arithmetic dual. -/
theorem functional_equation (s : ℂ) :
    (idealPair I μ hS hsupp).Λ ((Module.finrank ℚ K : ℂ) - s) =
      (((idealFactor I)⁻¹ : ℝ) : ℂ) • (idealPair I μ hS hsupp).symm.Λ s := by
  have he := (idealPair I μ hS hsupp).functional_equation s
  change (idealPair I μ hS hsupp).Λ (((Module.finrank ℚ K : ℝ) : ℂ) - s) =
    (((idealFactor I)⁻¹ : ℝ) : ℂ) • (idealPair I μ hS hsupp).symm.Λ s at he
  simpa only [Complex.ofReal_natCast] using he

/-- Both possible poles of the radial transform are explicit, at zero and the field degree. -/
theorem differentiableAt_average {s : ℂ} (hs : s ≠ 0) (hd : s ≠ (Module.finrank ℚ K : ℂ)) :
    DifferentiableAt ℂ (idealPair I μ hS hsupp).Λ s :=
  (idealPair I μ hS hsupp).differentiableAt_Λ (Or.inl hs) (Or.inl (by
    change s ≠ ((Module.finrank ℚ K : ℝ) : ℂ)
    simpa only [Complex.ofReal_natCast] using hd))

theorem unitDomain_bounded : Bornology.IsBounded (unitDomain K) :=
  ZSpan.fundamentalDomain_isBounded _

instance unitDomain_finiteMeasure : IsFiniteMeasure (volume.restrict (unitDomain K)) :=
  isFiniteMeasure_restrict.2 unitDomain_bounded.measure_lt_top.ne

theorem in_unitDomain_closure :
    ∀ᵐ z ∂volume.restrict (unitDomain K), z ∈ closure (unitDomain K) := by
  have hm : MeasurableSet (unitDomain K) := ZSpan.fundamentalDomain_measurableSet _
  exact (ae_restrict_mem hm).mono fun _ hz => subset_closure hz

/-- The pair for ordinary Lebesgue measure on the fundamental domain of logarithmic units. -/
def unitDomainPair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : WeakFEPair ℂ :=
  idealPair I (volume.restrict (unitDomain K)) unitDomain_bounded.isCompact_closure in_unitDomain_closure

/-- The constant term on either side is the field regulator. -/
theorem unitDomainPair_constants :
    (unitDomainPair I).f₀ = (regulator K : ℂ) ∧ (unitDomainPair I).g₀ = (regulator K : ℂ) := by
  change (((volume.restrict (unitDomain K)).real univ : ℂ) = _) ∧ _
  have h := (measureReal_restrict_apply_univ (μ := volume) (unitDomain K)).trans (unitDomain_volume K)
  exact ⟨congrArg Complex.ofReal h, congrArg Complex.ofReal h⟩

/-- The real function under the Mellin transform on the fundamental domain is the full
theta average minus the regulator. -/
theorem unitDomainPair_hasMellin {s : ℂ} (hs : (Module.finrank ℚ K : ℝ) < s.re) :
    HasMellin (fun r => (((∫ z in unitDomain K, ElevenWeilThetaUnits.thetaLog I.val r z) -
      regulator K : ℝ) : ℂ)) s ((unitDomainPair I).Λ s) := by
  have h := (unitDomainPair I).hasMellin (s := s) hs
  rw [(unitDomainPair_constants I).1] at h
  change HasMellin (fun r => ((∫ z in unitDomain K, ElevenWeilThetaUnits.thetaLog I.val r z : ℝ) : ℂ) -
    (regulator K : ℂ)) s ((unitDomainPair I).Λ s) at h
  simpa only [Complex.ofReal_sub] using h

end Proofs.Beal.ElevenWeilIdealFEPair
