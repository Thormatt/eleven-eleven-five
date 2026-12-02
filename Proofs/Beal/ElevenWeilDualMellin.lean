module

public import Proofs.Beal.ElevenWeilIdealFEPair
public import Proofs.Beal.ElevenWeilUnitReflection
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected

/-! # The arithmetic dual in the unit-domain Mellin functional equation -/

@[expose] public section
namespace Proofs.Beal.ElevenWeilDualMellin

open NumberField Set Filter
open ElevenWeilIdealFEPair ElevenWeilUnitReflection ElevenWeilRadialInversion
open scoped Classical nonZeroDivisors Topology

variable {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-- In the half-plane of absolute convergence, both sides are the Mellin transform of
the unreflected theta average of the arithmetic dual, with its regulator removed. -/
theorem symm_eq_dual_of_re_gt {s : ℂ} (hs : (Module.finrank ℚ K : ℝ) < s.re) :
    (unitDomainPair I).symm.Λ s = (unitDomainPair (dualUnit I)).Λ s := by
  have hf : (unitDomainPair I).symm.f = (unitDomainPair (dualUnit I)).f := by
    funext r
    exact congrArg Complex.ofReal (integral_thetaLog_neg (dualUnit I).val r)
  have hc : (unitDomainPair I).symm.f₀ = (unitDomainPair (dualUnit I)).f₀ :=
    (unitDomainPair_constants I).2.trans (unitDomainPair_constants (dualUnit I)).1.symm
  have hm := (unitDomainPair I).symm.hasMellin (s := s) hs
  rw [hf, hc] at hm
  exact hm.2.symm.trans ((unitDomainPair (dualUnit I)).hasMellin (s := s) hs).2

private theorem reflected_eq (s : ℂ) :
    (unitDomainPair I).Λ ((Module.finrank ℚ K : ℂ) - s) =
      (((idealFactor I)⁻¹ : ℝ) : ℂ) • (unitDomainPair I).symm.Λ s := by
  exact ElevenWeilIdealFEPair.functional_equation I _ _ _ s

/-- The reflected Mellin variable exchanges the ideal and its arithmetic dual in the
dual ideal's half-plane of convergence. -/
theorem functional_equation_of_re_gt {s : ℂ} (hs : (Module.finrank ℚ K : ℝ) < s.re) :
    (unitDomainPair I).Λ ((Module.finrank ℚ K : ℂ) - s) =
      (((idealFactor I)⁻¹ : ℝ) : ℂ) • (unitDomainPair (dualUnit I)).Λ s := by
  rw [reflected_eq, symm_eq_dual_of_re_gt I hs]

/-- The two continuations agree throughout the plane away from their possible poles. -/
theorem symm_eq_dual {s : ℂ} (h₀ : s ≠ 0) (hd : s ≠ (Module.finrank ℚ K : ℂ)) :
    (unitDomainPair I).symm.Λ s = (unitDomainPair (dualUnit I)).Λ s := by
  let d : ℝ := Module.finrank ℚ K
  let U : Set ℂ := ({0, (d : ℂ)} : Set ℂ)ᶜ
  have hfin : ({0, (d : ℂ)} : Set ℂ).Finite := (finite_singleton _).insert _
  have hopen : IsOpen U := hfin.isClosed.isOpen_compl
  have hconn : IsPreconnected U :=
    (hfin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hmem {z : ℂ} : z ∈ U ↔ z ≠ 0 ∧ z ≠ (d : ℂ) := by simp [U]
  have analytic (P : WeakFEPair ℂ) (hk : P.k = d) : AnalyticOnNhd ℂ P.Λ U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    obtain ⟨hz₀, hzd⟩ := hmem.mp hz
    exact (P.differentiableAt_Λ (Or.inl hz₀) (Or.inl (hk.symm ▸ hzd))).differentiableWithinAt
  have hdpos : 0 < d := (unitDomainPair I).hk
  let a : ℂ := ((d + 1 : ℝ) : ℂ)
  have ha : d < a.re := by change d < d + 1; linarith
  have haU : a ∈ U := by
    apply hmem.mpr
    constructor
    · intro h
      have ht := congrArg Complex.re h
      simp [a] at ht
      linarith
    · intro h
      have ht := congrArg Complex.re h
      simp [a] at ht
  have hnear : (unitDomainPair I).symm.Λ =ᶠ[𝓝 a] (unitDomainPair (dualUnit I)).Λ := by
    filter_upwards [(isOpen_lt (continuous_const (y := d)) Complex.continuous_re).mem_nhds ha] with z hz
    exact symm_eq_dual_of_re_gt I hz
  apply (analytic (unitDomainPair I).symm rfl).eqOn_of_preconnected_of_eventuallyEq
    (analytic (unitDomainPair (dualUnit I)) rfl) hconn haU hnear
  exact hmem.mpr ⟨h₀, by simpa only [d, Complex.ofReal_natCast] using hd⟩

/-- The functional equation with the actual different-dual fractional ideal. -/
theorem functional_equation_dual {s : ℂ} (h₀ : s ≠ 0) (hd : s ≠ (Module.finrank ℚ K : ℂ)) :
    (unitDomainPair I).Λ ((Module.finrank ℚ K : ℂ) - s) =
      (((idealFactor I)⁻¹ : ℝ) : ℂ) • (unitDomainPair (dualUnit I)).Λ s := by
  rw [reflected_eq, symm_eq_dual I h₀ hd]

end Proofs.Beal.ElevenWeilDualMellin
