module

public import Proofs.Beal.ElevenWeilThetaUnits
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Radial theta inversion averaged over unit shapes

In the reciprocal radial variable the weight is the field degree and the
coefficient is the inverse of the ideal norm times the square root of the
absolute discriminant. Inversion reflects every logarithmic shape.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilRadialInversion

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem MeasureTheory
open ElevenWeilPlaceScaling ElevenWeilThetaUnits ElevenWeilUnitParameters
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- The arithmetic dual ideal in the functional equation. -/
noncomputable def dualIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K :=
  (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * I.val⁻¹

/-- The positive denominator of the theta inversion coefficient. -/
noncomputable def idealFactor (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm I.val : ℝ) * Real.sqrt |(discr K : ℝ)|

theorem idealFactor_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : 0 < idealFactor I := by
  have hn : 0 < FractionalIdeal.absNorm I.val :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero))
  have hD : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  exact mul_pos (by exact_mod_cast hn) (Real.sqrt_pos.mpr (abs_pos.mpr hD))

/-- Pointwise inversion at the reciprocal radius, with reflected norm-one shape and the
different-dual ideal. -/
theorem thetaLog_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {r : ℝ} (hr : 0 < r) (z : logSpace K) :
    thetaLog I.val (1/r) z =
      (r ^ Module.finrank ℚ K / idealFactor I) * thetaLog (dualIdeal I) r (-z) := by
  let t (w : InfinitePlace K) := (1/r) * normalizedScale z w
  have ht (w) : 0 < t w := mul_pos (one_div_pos.mpr hr) (normalizedScale_pos z w)
  have hvol : placeVolume t = (1/r) ^ Module.finrank ℚ K := prod_radial_scale _ _
  have hinv : (fun w => (t w)⁻¹) = fun w => r * normalizedScale (-z) w := by
    funext w
    simp only [t, normalizedScale_neg, one_div, mul_inv_rev, inv_inv, mul_comm]
  have h := theta_inversion_different I t ht
  rw [hvol, hinv] at h
  change _ = _ * thetaLog (dualIdeal I) r (-z) at h
  refine h.trans ?_
  congr 1
  have hpow : ((1/r)^Module.finrank ℚ K)⁻¹ = r^Module.finrank ℚ K := by
    rw [one_div, ← inv_pow, inv_inv]
  rw [mul_inv_rev, mul_inv_rev, hpow, idealFactor, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The shape integral with any measure, in particular a restriction to a unit
fundamental domain. Reflection is retained explicitly on the dual side. -/
theorem integral_thetaLog_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {r : ℝ} (hr : 0 < r)
    (μ : Measure (logSpace K)) :
    (∫ z, thetaLog I.val (1/r) z ∂μ) = (r ^ Module.finrank ℚ K / idealFactor I) *
      ∫ z, thetaLog (dualIdeal I) r (-z) ∂μ := by
  simp_rw [thetaLog_inv I hr]
  rw [integral_const_mul]

/-- The shape integral on a set equals the dual integral on its reflected set. -/
theorem setIntegral_thetaLog_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {r : ℝ} (hr : 0 < r)
    (S : Set (logSpace K)) :
    (∫ z in S, thetaLog I.val (1/r) z) = (r ^ Module.finrank ℚ K / idealFactor I) *
      ∫ z in (fun u : logSpace K => -u) '' S, thetaLog (dualIdeal I) r z := by
  rw [integral_thetaLog_inv I hr]
  congr 1
  exact ((Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_image_emb
    (Homeomorph.neg _).isClosedEmbedding.measurableEmbedding _ S).symm

/-- Complex scalar form of the radial shape identity, matching WeakFEPair.h_feq with
weight [K : ℚ] and coefficient idealFactor(I)⁻¹. -/
theorem radial_h_feq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (μ : Measure (logSpace K))
    (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
    ((∫ z, thetaLog I.val (1/r) z ∂μ : ℝ) : ℂ) =
      ((↑((idealFactor I)⁻¹) : ℂ) * ↑(r ^ (Module.finrank ℚ K : ℝ))) •
        ((∫ z, thetaLog (dualIdeal I) r (-z) ∂μ : ℝ) : ℂ) := by
  rw [integral_thetaLog_inv I hr μ, Real.rpow_natCast, smul_eq_mul]
  push_cast
  ring

end Proofs.Beal.ElevenWeilRadialInversion
