module

public import Proofs.Beal.ElevenChartIdealIdentity
public import Proofs.Beal.ElevenChartKummer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The good dyadic chart and the monic curve are isomorphic -/

@[expose] public section

namespace Proofs.Beal.ElevenChartModel

open Polynomial ElevenAffineRing ElevenChartKummer
open QuadraticAlgebra hiding C
open scoped nonZeroDivisors

local notation "k" => ElevenDyadicCompletion.LocalField
local notation "j" => ElevenDyadicCompletion.embed
local notation "c₀" => ElevenDyadicCompletion.embed elevenCurveConstant

noncomputable def goodPolynomial : k[X] := C pi⁻¹ * ((1+X)^5 - 1)
noncomputable abbrev GoodRing := ElevenChartIdealIdentity.ChartRing goodPolynomial
noncomputable abbrev MonicRing := CoordinateRing c₀

noncomputable def sInMonic : k[X] := C pi⁻¹ * X - 1
noncomputable def xInGood : k[X] := C pi * (1+X)

theorem pi_ne_zero : pi ≠ 0 := by
  have hn : 2 - realTraceElement ≠ 0 := by
    intro hz
    have ht := realTrace_zero
    rw [← sub_eq_zero.mp hz] at ht
    norm_num [elevenTracePolynomial] at ht
  simpa only [pi, map_zero] using ElevenDyadicCompletion.embed.injective.ne hn

theorem curveConstant_eq : c₀ = pi^5 - (pi^3*(1/2))^2 := by
  have eq : elevenCurveConstant =
      (2-realTraceElement)^5 - ((2-realTraceElement)^3*(1/2))^2 := by
    unfold elevenCurveConstant
    ring
  simpa only [pi, map_sub, map_pow, map_mul, map_ofNat, map_one, map_div₀] using congrArg j eq

@[simp] theorem xInGood_comp_sInMonic : xInGood.comp sInMonic = X := by
  simp only [xInGood, mul_comp, add_comp, one_comp, X_comp, C_comp, sInMonic]
  rw [add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ pi_ne_zero, map_one, one_mul]

@[simp] theorem sInMonic_comp_xInGood : sInMonic.comp xInGood = X := by
  simp only [sInMonic, sub_comp, mul_comp, one_comp, X_comp, C_comp, xInGood]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ pi_ne_zero, map_one, one_mul]
  ring

local notation "B" => (C (pi^3) : k[X])
local notation "T" => (C ((pi^3)⁻¹) : k[X])
local notation "H" => (C (1/2 : k) : k[X])

private theorem scale_inverse : B*T = 1 := by
  rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ pi_ne_zero), map_one]

private theorem twice_half : 2*H = 1 := by
  have eq : (2:k)*(1/2) = 1 := by norm_num
  simpa only [map_mul, map_ofNat, map_one] using congrArg (C : k →+* k[X]) eq

private theorem branch_comp : (branchPolynomial c₀).comp xInGood =
    (B*H)^2 + goodPolynomial * B^2 := by
  have hscale : B^2 * C pi⁻¹ = (C pi)^5 := by
    rw [← map_pow, ← map_mul, ← map_pow]
    congr 1
    field_simp [pi_ne_zero]
  have hc : C c₀ = (C pi : k[X])^5 - (B*H)^2 := by
    rw [curveConstant_eq, map_sub, map_pow, map_pow, map_mul]
  simp only [branchPolynomial, sub_comp, pow_comp, X_comp, C_comp, xInGood, mul_pow, mul_comp, hc,
    goodPolynomial]
  linear_combination -((1+X)^5-1)*hscale

noncomputable def toGoodFn (z : MonicRing) : GoodRing :=
  ⟨z.re.comp xInGood + B*H*z.im.comp xInGood, B*z.im.comp xInGood⟩

noncomputable def toMonicFn (z : GoodRing) : MonicRing :=
  ⟨z.re.comp sInMonic - H*z.im.comp sInMonic, T*z.im.comp sInMonic⟩

noncomputable def toGood : MonicRing ≃+* GoodRing where
  toFun := toGoodFn
  invFun := toMonicFn
  left_inv z := by
    apply QuadraticAlgebra.ext
    · simp only [toMonicFn, toGoodFn, add_comp, mul_comp, C_comp, comp_assoc,
        xInGood_comp_sInMonic, comp_X]; ring
    · simp only [toMonicFn, toGoodFn, mul_comp, C_comp, comp_assoc, xInGood_comp_sInMonic, comp_X]
      linear_combination (z.im)*scale_inverse
  right_inv z := by
    apply QuadraticAlgebra.ext
    · simp only [toMonicFn, toGoodFn, sub_comp, mul_comp, C_comp, comp_assoc,
        sInMonic_comp_xInGood, comp_X]
      linear_combination (H*z.im)*scale_inverse
    · simp only [toMonicFn, toGoodFn, mul_comp, C_comp, comp_assoc, sInMonic_comp_xInGood, comp_X]
      linear_combination (z.im)*scale_inverse
  map_add' z w := by
    apply QuadraticAlgebra.ext <;> simp [toGoodFn, add_comp] <;> ring
  map_mul' z w := by
    apply QuadraticAlgebra.ext
    · simp only [toGoodFn, re_mul, im_mul, zero_mul, add_zero, add_comp, mul_comp, branch_comp]
      ring
    · simp only [toGoodFn, re_mul, im_mul, zero_mul, add_zero, add_comp, mul_comp]
      linear_combination -(B^2*z.im.comp xInGood*w.im.comp xInGood)*twice_half

/-- The change s = x/π - 1, W = y/π³ - 1/2 from the good to the monic coordinate ring. -/
noncomputable def toMonic : GoodRing ≃+* MonicRing := toGood.symm

@[simp] theorem toMonic_base (p : k[X]) :
    toMonic (algebraMap k[X] GoodRing p) = algebraMap k[X] MonicRing (p.comp sInMonic) := by
  apply QuadraticAlgebra.ext <;> simp [toMonic, toGood, toMonicFn]

@[simp] theorem toMonic_symm_base (p : k[X]) :
    toMonic.symm (algebraMap k[X] MonicRing p) = algebraMap k[X] GoodRing (p.comp xInGood) := by
  apply QuadraticAlgebra.ext <;> simp [toMonic, toGood, toGoodFn]

theorem toMonic_omega : toMonic omega =
    algebraMap k[X] MonicRing T * omega - algebraMap k[X] MonicRing H := by
  apply QuadraticAlgebra.ext <;> simp [toMonic, toGood, toMonicFn]

theorem toMonic_symm_omega : toMonic.symm omega =
    algebraMap k[X] GoodRing B * (omega + algebraMap k[X] GoodRing H) := by
  change toGoodFn (omega : MonicRing) = _
  simp only [toGoodFn, re_omega, im_omega, zero_comp, one_comp, mul_one, zero_add]
  generalize B = b
  generalize H = h
  apply QuadraticAlgebra.ext <;> simp

@[simp] theorem toMonic_constant (a : k) :
    toMonic (algebraMap k[X] GoodRing (C a)) = algebraMap k[X] MonicRing (C a) := by
  rw [toMonic_base, C_comp]

/-- The coordinate change fixes the dyadic coefficient field. -/
noncomputable def toMonicAlg : GoodRing ≃ₐ[k] MonicRing :=
  { toMonic with commutes' := toMonic_constant }

instance monicDedekind : IsDedekindDomain MonicRing :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (by
    simpa only [map_zero] using
      ElevenDyadicCompletion.embed.injective.ne ElevenAffinePoints.elevenCurveConstant_ne_zero)

instance goodDedekind : IsDedekindDomain GoodRing := by
  let hd : IsDomain GoodRing := MulEquiv.isDomain MonicRing toMonic.toMulEquiv
  let hn := isNoetherianRing_of_surjective MonicRing GoodRing toMonic.symm.toRingHom
    toMonic.symm.surjective
  let hl := Ring.DimensionLEOne.of_ringEquiv toMonic
  let hc := IsIntegrallyClosed.of_equiv toMonic.symm
  exact {hd, hn, hl, hc with}

/-- Transporting ideal classes along the coordinate change. -/
noncomputable abbrev toMonicClass : ClassGroup GoodRing ≃* ClassGroup MonicRing :=
  ClassGroup.mulEquiv toMonic

theorem toMonicClass_mk0 (I : (Ideal GoodRing)⁰) :
    toMonicClass (ClassGroup.mk0 I) = ClassGroup.mk0 ⟨I.1.map toMonic,
      mem_nonZeroDivisors_iff_ne_zero.mpr ((Ideal.map_eq_bot_iff_of_injective toMonic.injective).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp I.2))⟩ :=
  ClassGroup.mulEquiv_mk0 toMonic I

end Proofs.Beal.ElevenChartModel
