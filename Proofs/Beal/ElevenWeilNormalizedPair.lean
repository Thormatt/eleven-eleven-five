module

public import Proofs.Beal.ElevenWeilIdealFEPair

/-! # Reciprocal radial scaling of the fractional-ideal theta pair -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilNormalizedPair

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open MeasureTheory Set Asymptotics Filter
open ElevenWeilIdealFEPair ElevenWeilThetaAverage ElevenWeilRadialInversion ElevenWeilUnitUnfolding
open scoped Classical nonZeroDivisors Topology NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The unique positive radius scaling whose degree-th power removes the ideal coefficient. -/
def scale (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (idealFactor I)^(-(Module.finrank ℚ K : ℝ)⁻¹)

theorem scale_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : 0 < scale I :=
  Real.rpow_pos_of_pos (idealFactor_pos I) _

theorem scale_rpow_degree (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    scale I ^ (Module.finrank ℚ K : ℝ) = (idealFactor I)⁻¹ := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [scale, ← Real.rpow_mul (idealFactor_pos I).le, neg_mul, inv_mul_cancel₀ hd, Real.rpow_neg_one]

theorem scaled_decay {f : ℝ → ℂ} {b a : ℝ} (ha : 0 < a)
    (h : f =O[atTop] (fun x : ℝ => x^b)) :
    (fun r => f (a*r)) =O[atTop] (fun r : ℝ => r^b) := by
  have ht : Tendsto (fun r : ℝ => a*r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).2 tendsto_id
  apply (h.comp_tendsto ht).trans
  refine (isBigO_const_mul_self (a^b) (fun r : ℝ => r^b) atTop).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  exact (Real.mul_rpow ha.le hr).symm

/-- Rescale the two sides reciprocally, for an abstract pair with positive real coefficient. -/
def rescalePair (P : WeakFEPair ℂ) (a : ℝ) (ha : 0 < a)
    (hε : P.ε = ((a^P.k : ℝ) : ℂ))
    (hf : ContinuousOn P.f (Ioi 0)) (hg : ContinuousOn P.g (Ioi 0)) : WeakFEPair ℂ where
  f r := P.f (a*r)
  g r := P.g (r/a)
  k := P.k
  ε := 1
  f₀ := P.f₀
  g₀ := P.g₀
  hf_int := (hf.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ hx => mul_pos ha hx)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (hg.comp (continuous_id.div_const a).continuousOn
    (fun _ hx => div_pos hx ha)).locallyIntegrableOn measurableSet_Ioi
  hk := P.hk
  hε := one_ne_zero
  h_feq := by
    intro r hr
    have hz : 0 < r/a := div_pos hr ha
    have hp : a^P.k * (r/a)^P.k = r^P.k := by
      rw [← Real.mul_rpow ha.le hz.le, show a*(r/a) = r by field_simp [ha.ne']]
    rw [show a*(1/r) = 1/(r/a) by field_simp [ha.ne', (show 0 < r from hr).ne'], P.h_feq _ hz, hε, ← Complex.ofReal_mul,
      hp, one_mul]
  hf_top b := scaled_decay ha (P.hf_top b)
  hg_top b := by
    simpa only [div_eq_mul_inv, mul_comm a⁻¹] using scaled_decay (a := a⁻¹) (inv_pos.mpr ha) (P.hg_top b)

variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

theorem pair_continuous_f : ContinuousOn (unitDomainPair I).f (Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn (continuousOn_average I _ id continuous_id
    unitDomain_bounded.isCompact_closure in_unitDomain_closure)

theorem pair_continuous_g : ContinuousOn (unitDomainPair I).g (Ioi 0) := by
  let S := closure (unitDomain K)
  have hS : IsCompact S := unitDomain_bounded.isCompact_closure
  have hm : ∀ᵐ z ∂volume.restrict (unitDomain K), -z ∈ (fun y : logSpace K => -y) '' S :=
    in_unitDomain_closure.mono fun z hz => ⟨z, hz, rfl⟩
  exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_average (dualUnit I) _
    Neg.neg continuous_neg (hS.image continuous_neg) hm)

/-- The actual ideal theta pair after removing the ideal-dependent coefficient. -/
def normalizedPair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : WeakFEPair ℂ :=
  rescalePair (unitDomainPair I) (scale I) (scale_pos I)
    (by change (((idealFactor I)⁻¹ : ℝ) : ℂ) = ↑(scale I ^ (Module.finrank ℚ K : ℝ))
        rw [scale_rpow_degree])
    (pair_continuous_f I) (pair_continuous_g I)

theorem normalizedPair_f (r : ℝ) : (normalizedPair I).f r = (unitDomainPair I).f (scale I*r) := rfl

theorem normalizedPair_g (r : ℝ) : (normalizedPair I).g r = (unitDomainPair I).g (r/scale I) := rfl

theorem normalizedPair_k : (normalizedPair I).k = (Module.finrank ℚ K : ℝ) := rfl

theorem normalizedPair_ε : (normalizedPair I).ε = 1 := rfl

theorem normalizedPair_constants :
    (normalizedPair I).f₀ = (regulator K : ℂ) ∧ (normalizedPair I).g₀ = (regulator K : ℂ) :=
  unitDomainPair_constants I

/-- On its half-plane of convergence the normalized transform has the exact complex scaling
factor from the change of radial variable. -/
theorem normalizedPair_Λ {s : ℂ} (hs : (Module.finrank ℚ K : ℝ) < s.re) :
    (normalizedPair I).Λ s = (scale I : ℂ)^(-s) * (unitDomainPair I).Λ s := by
  rw [← ((normalizedPair I).hasMellin hs).2, ← ((unitDomainPair I).hasMellin hs).2]
  exact mellin_comp_mul_left (fun r => (unitDomainPair I).f r - (unitDomainPair I).f₀) s (scale_pos I)

/-- The symmetric transform acquires the reciprocal scale factor. -/
theorem normalizedPair_symm_Λ {s : ℂ} (hs : (Module.finrank ℚ K : ℝ) < s.re) :
    (normalizedPair I).symm.Λ s = (((scale I)⁻¹ : ℝ) : ℂ)^(-s) * (unitDomainPair I).symm.Λ s := by
  rw [← ((normalizedPair I).symm.hasMellin hs).2, ← ((unitDomainPair I).symm.hasMellin hs).2]
  change mellin (fun r => (unitDomainPair I).g (r / scale I) - (unitDomainPair I).g₀) s =
    (((scale I)⁻¹ : ℝ) : ℂ)^(-s) * mellin (fun r => (unitDomainPair I).g r - (unitDomainPair I).g₀) s
  simpa only [div_eq_mul_inv, mul_comm (scale I)⁻¹, smul_eq_mul] using
    mellin_comp_mul_left (fun r => (unitDomainPair I).g r - (unitDomainPair I).g₀) s
      (inv_pos.mpr (scale_pos I))

end Proofs.Beal.ElevenWeilNormalizedPair
