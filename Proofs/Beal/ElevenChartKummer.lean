module

public import Proofs.Beal.ElevenCurveLocalization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The dyadic Kummer value on the degree-two chart -/

@[expose] public section

namespace Proofs.Beal.ElevenChartKummer

open Polynomial ElevenAffineRing ElevenCurveLocalization ElevenMumfordKummer
  ElevenReducedHalving ElevenSelmerUnits ElevenHalvingIdeals

local notation "k" => ElevenDyadicCompletion.LocalField
local notation "c₀" => ElevenDyadicCompletion.embed elevenCurveConstant
local notation "F" => branchPolynomial c₀
local notation "E" => LocalBranchField
local notation "ι" => algebraMap k E

local instance : IsDedekindDomain (CoordinateRing c₀) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (by
    simpa only [map_zero] using
      ElevenDyadicCompletion.embed.injective.ne ElevenAffinePoints.elevenCurveConstant_ne_zero)

noncomputable def pi : k := ElevenDyadicCompletion.embed (2 - realTraceElement)

noncomputable abbrev theta : E := AdjoinRoot.root F

/-- The first Mumford polynomial expressed in the monic curve coordinate. -/
noncomputable def chartU (e₁ e₂ : k) : k[X] :=
  (X - C pi)^2 - C (pi*e₁)*(X - C pi) + C (pi^2*e₂)

theorem chartU_monic (e₁ e₂ : k) : (chartU e₁ e₂).Monic := by
  unfold chartU
  monicity <;> norm_num

theorem chartU_natDegree (e₁ e₂ : k) : (chartU e₁ e₂).natDegree = 2 := by
  unfold chartU
  compute_degree <;> norm_num

private theorem mk_ne_zero_of_low_degree {p : k[X]} (hp : p ≠ 0) (hd : p.natDegree < 5) :
    AdjoinRoot.mk F p ≠ 0 := by
  intro hz
  have h := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hz) hp
  rw [branchPolynomial, natDegree_X_pow_sub_C] at h
  omega

theorem theta_sub_pi_ne_zero : theta - ι pi ≠ 0 := by
  have h := mk_ne_zero_of_low_degree (monic_X_sub_C pi).ne_zero
    (by rw [natDegree_X_sub_C]; decide)
  simpa only [← AdjoinRoot.aeval_eq, map_sub, aeval_X, aeval_C] using h

/-- The constant multiplying the chart parameters in the branch field. -/
noncomputable def beta : E := ι pi / (theta - ι pi)

theorem one_sub_generator_sq_ne_zero : 1 - localGenerator^2 ≠ 0 := by
  intro hz
  have h : localGenerator^2 * theta = ι pi := localGenerator_sq_mul_root
  rw [← sub_eq_zero.mp hz, one_mul] at h
  exact theta_sub_pi_ne_zero (sub_eq_zero.mpr h)

theorem beta_eq_generator : beta = localGenerator^2 / (1 - localGenerator^2) := by
  rw [beta, div_eq_div_iff theta_sub_pi_ne_zero one_sub_generator_sq_ne_zero]
  have h : localGenerator^2 * theta = ι pi := localGenerator_sq_mul_root
  linear_combination -h

noncomputable def phi (e₁ e₂ : k) : E := 1 - ι e₁ * beta + ι e₂ * beta^2

private theorem five_ne_zero : (5 : E) ≠ 0 := by
  simpa only [map_ofNat, map_zero] using (algebraMap k E).injective.ne (by norm_num : (5 : k) ≠ 0)

/-- Common denominator of the two depth-one Kummer samples. -/
theorem clearing_scalar_ne_zero : 5 * (1 - localGenerator^2) ≠ 0 :=
  mul_ne_zero five_ne_zero one_sub_generator_sq_ne_zero

private theorem cleared_phi_parameter (z : k) :
    (5*(1-localGenerator^2))^2 * phi (2*(pi/5)) (z*(pi/5)^2) =
      25*(1-localGenerator^2)^2 - 10*ι pi*localGenerator^2*(1-localGenerator^2) +
        ι z*(ι pi)^2*localGenerator^4 := by
  let d := 1 - localGenerator^2
  have hb : beta*d = localGenerator^2 := by
    rw [beta_eq_generator]
    exact div_mul_cancel₀ _ one_sub_generator_sq_ne_zero
  simp only [phi, map_mul, map_div₀, map_pow, map_ofNat]
  calc
    _ = 25*d^2 - 10*((ι pi / 5)*5)*(beta*d)*d +
        ι z*((ι pi / 5)*5)^2*(beta*d)^2 := by dsimp only [d]; ring
    _ = _ := by rw [div_mul_cancel₀ _ five_ne_zero, hb]; dsimp only [d]; ring

/-- Cleared integral input for the sample with zero second coordinate. -/
theorem cleared_phi_A :
    (5*(1-localGenerator^2))^2 * phi (2*(pi/5)) 0 =
      25*(1-localGenerator^2)^2 - 10*ι pi*localGenerator^2*(1-localGenerator^2) := by
  simpa using cleared_phi_parameter 0

/-- Cleared integral input for the sample with quadratic second coordinate. -/
theorem cleared_phi_B :
    (5*(1-localGenerator^2))^2 * phi (2*(pi/5)) (2*(pi/5)^2) =
      25*(1-localGenerator^2)^2 - 10*ι pi*localGenerator^2*(1-localGenerator^2) +
        2*(ι pi)^2*localGenerator^4 := by
  simpa only [map_ofNat] using cleared_phi_parameter 2

theorem chartU_at_root (e₁ e₂ : k) :
    AdjoinRoot.mk F (chartU e₁ e₂) = (theta - ι pi)^2 * phi e₁ e₂ := by
  rw [← AdjoinRoot.aeval_eq]
  simp only [chartU, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
  change (theta - ι pi)^2 - (ι pi * ι e₁)*(theta - ι pi) + (ι pi)^2 * ι e₂ = _
  have hb : beta * (theta - ι pi) = ι pi := div_mul_cancel₀ _ theta_sub_pi_ne_zero
  calc
    _ = (theta - ι pi)^2 - ((beta*(theta - ι pi)) * ι e₁)*(theta - ι pi) +
        (beta*(theta - ι pi))^2 * ι e₂ := by rw [hb]
    _ = _ := by unfold phi; ring

theorem phi_ne_zero (e₁ e₂ : k) : phi e₁ e₂ ≠ 0 := by
  have hn := mk_ne_zero_of_low_degree (chartU_monic e₁ e₂).ne_zero
    (by rw [chartU_natDegree]; decide)
  rw [chartU_at_root] at hn
  exact right_ne_zero_of_mul hn

/-- The ideal class of the two-point chart, translated by twice the base class. -/
noncomputable def chartClass (e₁ e₂ : k) (v : k[X]) (P₀ : ClassGroup (CoordinateRing c₀)) :
    ClassGroup (CoordinateRing c₀) := ClassGroup.mk0 (mumfordNonzero F (chartU e₁ e₂) v
      (chartU_monic e₁ e₂).ne_zero) / P₀^2

/-- Any compatible ordinate and any base class give the same chart Kummer formula. -/
theorem chartClass_kummer (e₁ e₂ : k) (v : k[X]) (P₀ : ClassGroup (CoordinateRing c₀))
    (hv : chartU e₁ e₂ ∣ F - v^2) :
    elevenLocalKummer (chartClass e₁ e₂ v P₀) =
      squareClass E (Units.mk0 (phi e₁ e₂) (phi_ne_zero e₁ e₂)) := by
  have hm := chartU_monic e₁ e₂
  have hd := chartU_natDegree e₁ e₂
  have huv := isCoprime_pair (isCoprime_branch ElevenLocalBranch.branch_irreducible hm.ne_zero
    (by rw [hd, natDegree_X_pow_sub_C]; decide)) hv
  rw [chartClass, _root_.map_div, map_pow, ElevenKummerExact.squareClass_pow_two, div_one]
  let d := Units.mk0 (theta - ι pi) theta_sub_pi_ne_zero
  let t := Units.mk0 (phi e₁ e₂) (phi_ne_zero e₁ e₂)
  have hunit : Units.map (RingHom.id E).toMonoidHom
      (mumfordUnit (c := c₀) (chartU e₁ e₂) hm.ne_zero) = d^2*t := by
    apply Units.ext
    change (mumfordUnit (c := c₀) (chartU e₁ e₂) hm.ne_zero : E) = (theta - ι pi)^2 * phi e₁ e₂
    rw [mumfordUnit_val hm (by omega), hd]
    simpa using chartU_at_root e₁ e₂
  have h := mumfordKummerTo (c := c₀) (RingHom.id E) (by norm_num) hm.ne_zero huv hv
  apply h.trans
  rw [hunit, map_mul, map_pow, ElevenKummerExact.squareClass_pow_two]
  exact one_mul ((squareClass E) t)

end Proofs.Beal.ElevenChartKummer
