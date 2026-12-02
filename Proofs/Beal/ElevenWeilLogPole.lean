module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # The local principal part of a weighted logarithmic derivative -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilLogPole

open Filter Set Complex
open scoped Topology

/-- Factor the logarithmic derivative near a zero of finite order. The remainder extends
analytically across the zero. -/
theorem logDeriv_principal_part {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hn : analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ ∀ᶠ z in 𝓝[≠] ρ,
      logDeriv f z = (analyticOrderNatAt f ρ : ℂ)/(z-ρ) + g z := by
  let m := analyticOrderNatAt f ρ
  obtain ⟨g,hg,hg₀,hlocal⟩ := (hf.analyticOrderNatAt_eq_iff hn).mp (rfl : analyticOrderNatAt f ρ = m)
  have he : f =ᶠ[𝓝[≠] ρ] (fun z => (z-ρ)^m * g z) := hlocal.filter_mono nhdsWithin_le_nhds
  refine ⟨logDeriv g, hg.deriv.div hg hg₀, ?_⟩
  filter_upwards [logDeriv_congr_nhdsNE he,
    (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := ρ) (s := {ρ}ᶜ)] with z hz hgz hga hzρ
  have hd : HasDerivAt (fun w : ℂ => w-ρ) 1 z := (hasDerivAt_id z).sub_const ρ
  rw [hz, logDeriv_fun_mul (f := fun w : ℂ => (w-ρ)^m) (g := g) z (pow_ne_zero m (sub_ne_zero.mpr hzρ)) hgz
    (hd.differentiableAt.pow m) hga.differentiableAt,
    logDeriv_fun_pow (f := fun w : ℂ => w-ρ) hd.differentiableAt, logDeriv_apply, hd.deriv, mul_one_div]

/-- Each zero contributes its multiplicity times the value of the analytic test.
The equality is on the punctured neighborhood where the simple-pole formula is used. -/
theorem weighted_principal_part {f Φ : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hΦ : AnalyticAt ℂ Φ ρ) (hn : analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ ∀ᶠ z in 𝓝[≠] ρ,
      Φ z * logDeriv f z = (analyticOrderNatAt f ρ : ℂ)*Φ ρ/(z-ρ) + g z := by
  obtain ⟨r, hr, hloc⟩ := logDeriv_principal_part hf hn
  let m : ℂ := analyticOrderNatAt f ρ
  refine ⟨fun z => m * dslope Φ ρ z + Φ z * r z,
    (analyticAt_const.mul (hΦ.dslope ρ)).add (hΦ.mul hr), ?_⟩
  filter_upwards [hloc, self_mem_nhdsWithin (a := ρ) (s := {ρ}ᶜ)] with z hz hzρ
  rw [hz, dslope_of_ne _ hzρ, slope_def_field]
  dsimp [m]
  ring

end Proofs.Beal.ElevenWeilLogPole
