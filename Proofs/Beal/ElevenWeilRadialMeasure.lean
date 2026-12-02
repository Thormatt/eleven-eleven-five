module

public import Proofs.Beal.ElevenWeilOrthantMellin
public import Proofs.Beal.ElevenWeilUnitParameters
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-! # Multiplicative place measure in the actual unit logarithms and log-radius -/

@[expose] public noncomputable section
namespace Proofs.Beal.ElevenWeilRadialMeasure

open MeasureTheory MeasureTheory.Measure NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open ElevenWeilUnitParameters ElevenWeilOrthantMellin
open scoped Classical NumberField ENNReal

variable {K : Type*} [Field K] [NumberField K]

/-- Positive scales from the ordinary log-radius and a vector in the actual place log space. -/
def radialScales (p : ℝ × logSpace K) (w : InfinitePlace K) : ℝ :=
  Real.exp p.1 * normalizedScale p.2 w

/-- Haar density factor for ordinary Lebesgue measure on the log space. -/
def radialJacobian (K : Type*) [Field K] [NumberField K] : ℝ :=
  (2⁻¹ : ℝ)^nrComplexPlaces K * Module.finrank ℚ K

private def marked (w : InfinitePlace K) : ℝ := if w = w₀ then 1 else 0

private def total : realSpace K →ₗ[ℝ] ℝ := ∑ w, LinearMap.proj w

private def offTotal : realSpace K →ₗ[ℝ] ℝ :=
  ∑ w : {w : InfinitePlace K // w ≠ w₀}, LinearMap.proj w.val

private theorem total_apply (x : realSpace K) : total x = ∑ w, x w := by
  simp [total]
private theorem offTotal_apply (x : realSpace K) :
    offTotal x = ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by simp [offTotal]

/-- Two rank-one updates send the coordinate at the marked place to the radial direction,
and complete the other coordinates by the sum-zero relation. -/
private def center (K : Type*) [Field K] [NumberField K] : realSpace K →ₗ[ℝ] realSpace K :=
  LinearMap.transvection (-offTotal) marked

private def placeLogs (K : Type*) [Field K] [NumberField K] : realSpace K →ₗ[ℝ] realSpace K :=
  (LinearMap.transvection total (fun w => (w.mult : ℝ) - marked w)).comp (center K)

private theorem total_center (x : realSpace K) : total (center K x) = x w₀ := by
  rw [center, LinearMap.transvection.apply, map_add, map_smul, total_apply x,
    Fintype.sum_eq_add_sum_subtype_ne _ w₀, total_apply, LinearMap.neg_apply, offTotal_apply]
  simp [marked]

private theorem logs_apply (x : realSpace K) (w : InfinitePlace K) :
    placeLogs K x w = (w.mult : ℝ) * x w₀ + fullLog (fun i => x i.val) w := by
  change center K x w + total (center K x) * ((w.mult : ℝ) - marked w) = _
  rw [total_center]
  change (x w + (-(offTotal x)) * marked w) + _ = _
  rw [offTotal_apply]
  by_cases hw : w = w₀ <;> simp [fullLog, marked, hw] <;> ring

private theorem logs_det : (placeLogs K).det = (Module.finrank ℚ K : ℝ) := by
  rw [placeLogs, LinearMap.det_comp, center, LinearMap.transvection.det, LinearMap.transvection.det,
    total_apply, LinearMap.neg_apply, offTotal_apply, Finset.sum_sub_distrib]
  simp only [← Nat.cast_sum, sum_mult_eq]
  simp [marked, fun w : {w : InfinitePlace K // w ≠ w₀} => w.property]

private def logsEquiv (K : Type*) [Field K] [NumberField K] : realSpace K ≃L[ℝ] realSpace K :=
  ((placeLogs K).equivOfDetNeZero (by
    rw [logs_det]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne')).toContinuousLinearEquiv

private def coordMap (x : realSpace K) : realSpace K := expMap (placeLogs K x)

private def derivative (x : realSpace K) : realSpace K →L[ℝ] realSpace K :=
  (fderiv_expMap (placeLogs K x)).comp (placeLogs K).toContinuousLinearMap

private theorem differentiates (x : realSpace K) : HasFDerivAt coordMap (derivative x) x :=
  (hasFDerivAt_expMap _).comp x (placeLogs K).toContinuousLinearMap.hasFDerivAt

private theorem coord_injective : Function.Injective (coordMap (K := K)) :=
  (injective_expMap K).comp (logsEquiv K).injective

private theorem coord_image : coordMap '' (Set.univ : Set (realSpace K)) = orthant K := by
  change (expMap ∘ (logsEquiv K)) '' Set.univ = Set.univ.pi (fun _ : InfinitePlace K => Set.Ioi 0)
  rw [Set.image_comp, Set.image_univ_of_surjective (logsEquiv K).surjective, ← expMap_source K,
    expMap.image_source_eq_target, expMap_target]

private theorem prod_inv_mult :
    (∏ w : InfinitePlace K, (w.mult : ℝ)⁻¹) = (2⁻¹ : ℝ)^nrComplexPlaces K := by
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  simp [mult_isReal, mult_isComplex]

private theorem jacobian (x : realSpace K) :
    |(derivative x).det| * (∏ w, coordMap x w)⁻¹ = radialJacobian K := by
  have hpos : 0 < ∏ w, coordMap x w := Finset.prod_pos fun w _ => expMap_pos _ w
  have hd : (derivative x).det = ((∏ w, coordMap x w) * ∏ w : InfinitePlace K, (w.mult : ℝ)⁻¹) *
      (Module.finrank ℚ K : ℝ) := by
    simp_rw [derivative, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, fderiv_expMap, ContinuousLinearMap.coe_pi,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_proj, LinearMap.det_pi,
      LinearMap.det_ring, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
    change (∏ w, coordMap x w * (w.mult : ℝ)⁻¹) * (placeLogs K).det = _
    rw [Finset.prod_mul_distrib, logs_det]
  rw [hd, prod_inv_mult, abs_of_pos (mul_pos (mul_pos hpos (by positivity))
    (Nat.cast_pos.mpr Module.finrank_pos)), radialJacobian]
  field_simp

private instance markedUnique : Unique {w : InfinitePlace K // w = w₀} where
  default := ⟨w₀, rfl⟩
  uniq w := Subtype.ext w.property

private def splitParams (K : Type*) [Field K] [NumberField K] : realSpace K ≃ᵐ ℝ × logSpace K :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K => ℝ) (fun w => w = w₀)).trans
    ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).prodCongr (MeasurableEquiv.refl _))

private theorem split_preserves :
    MeasurePreserving (splitParams K) volume volume := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K => ℝ) (fun w => w = w₀)
  have hs : MeasurePreserving e volume (volume.prod volume) := by
    have h := volume_preserving_piEquivPiSubtypeProd (fun _ : InfinitePlace K => ℝ) (fun w => w = w₀)
    let S := {w : InfinitePlace K // w = w₀}
    let vol (inst : Fintype S) : Measure (S → ℝ) := @volume _
      (@MeasureSpace.pi S inst (fun _ => ℝ) (fun _ => Real.measureSpace))
    let i₁ : Fintype S := Subtype.fintype (fun w : InfinitePlace K => w = w₀)
    let i₂ : Fintype S := Fintype.subtypeEq w₀
    have hv : vol i₁ = vol i₂ := congrArg vol (Subsingleton.elim _ _)
    change MeasurePreserving e volume ((vol i₁).prod volume) at h
    change MeasurePreserving e volume ((vol i₂).prod volume)
    exact hv ▸ h
  rw [volume_eq_prod ℝ (logSpace K)]
  exact ((volume_preserving_funUnique {w : InfinitePlace K // w = w₀} ℝ).prod
    (MeasurePreserving.id (volume : Measure (logSpace K)))).comp hs

private theorem coord_split (x : realSpace K) : coordMap x = radialScales (splitParams K x) := by
  funext w
  change Real.exp ((w.mult : ℝ)⁻¹ * placeLogs K x w) =
    Real.exp (x w₀) * Real.exp (fullLog (fun i => x i.val) w / w.mult)
  rw [logs_apply, ← Real.exp_add]
  congr 1
  field_simp [mult_coe_ne_zero]

private theorem continuous_radial : Continuous (radialScales (K := K)) := by
  apply continuous_pi
  intro w
  exact (Real.continuous_exp.comp continuous_fst).mul ((continuous_normalizedScale w).comp continuous_snd)

/-- Change of variables for nonnegative integrals from coordinatewise multiplicative Haar
measure to the product of ordinary Lebesgue measures on ℝ and the actual unit log space. -/
theorem lintegral_radial {f : realSpace K → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in orthant K, ENNReal.ofReal ((∏ w, t w)⁻¹) * f t) =
      ENNReal.ofReal (radialJacobian K) * ∫⁻ p : ℝ × logSpace K, f (radialScales p) := by
  rw [← coord_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    (fun x _ => (differentiates x).hasFDerivWithinAt) coord_injective.injOn, Measure.restrict_univ]
  simp_rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), jacobian, coord_split]
  have hf' : Measurable (fun x => f (radialScales (splitParams K x))) :=
    (hf.comp continuous_radial.measurable).comp (splitParams K).measurable
  rw [lintegral_const_mul _ hf']
  exact congrArg (_ * ·) (split_preserves.lintegral_comp_emb (splitParams K).measurableEmbedding
    (fun p => f (radialScales p)))

/-- Absolute integrability is equivalent under the radial and actual log-space coordinates. -/
theorem integrableOn_radial_iff (f : realSpace K → ℂ) :
    IntegrableOn (fun t => ((∏ w, t w)⁻¹ : ℝ) • f t) (orthant K) ↔
      Integrable (fun p : ℝ × logSpace K => f (radialScales p)) := by
  rw [← coord_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun x _ => (differentiates x).hasFDerivWithinAt) coord_injective.injOn,
    integrableOn_univ]
  simp_rw [smul_smul, jacobian, coord_split]
  have hc : radialJacobian K ≠ 0 := by
    unfold radialJacobian
    have := Module.finrank_pos (R := ℚ) (M := K)
    positivity
  rw [integrable_fun_smul_iff hc]
  exact split_preserves.integrable_comp_emb (g := fun p => f (radialScales p))
    (splitParams K).measurableEmbedding

/-- The complex integral in radial coordinates, with ordinary du and ordinary Lebesgue dz. -/
theorem integral_radial (f : realSpace K → ℂ) :
    (∫ t in orthant K, ((∏ w, t w)⁻¹ : ℝ) • f t) =
      radialJacobian K • ∫ p : ℝ × logSpace K, f (radialScales p) := by
  rw [← coord_image, integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => (differentiates x).hasFDerivWithinAt) coord_injective.injOn, Measure.restrict_univ]
  simp_rw [smul_smul, jacobian, coord_split]
  rw [integral_smul]
  exact congrArg (_ • ·) (split_preserves.integral_comp' (fun p => f (radialScales p)))

/-- The weighted scale product depends only on the log-radius. -/
theorem volume_radial (p : ℝ × logSpace K) :
    ElevenWeilPlaceScaling.placeVolume (radialScales p) =
      Real.exp (p.1 * Module.finrank ℚ K) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact prod_radial_scale (Real.exp p.1) p.2

/-- The single field-element Mellin integrand is absolutely integrable in actual radial
and log-unit coordinates. -/
theorem integrable_radial_mellin {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun p : ℝ × logSpace K => (Real.exp (p.1 * Module.finrank ℚ K) : ℂ)^s *
      ElevenWeilPlaceScaling.placeGaussian (radialScales p) x) := by
  simpa only [volume_radial] using
    (integrableOn_radial_iff (fun t => (ElevenWeilPlaceScaling.placeVolume t : ℂ)^s *
      ElevenWeilPlaceScaling.placeGaussian t x)).mp (integrableOn_haar hx hs)

/-- The normalized radial integral with its Gamma factors, valid for a nonzero field element. -/
theorem integral_radial_mellin {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    radialJacobian K • (∫ p : ℝ × logSpace K, (Real.exp (p.1 * Module.finrank ℚ K) : ℂ)^s *
      ElevenWeilPlaceScaling.placeGaussian (radialScales p) x) = mellinValue x s := by
  simpa only [volume_radial] using
    (integral_radial (fun t => (ElevenWeilPlaceScaling.placeVolume t : ℂ)^s *
      ElevenWeilPlaceScaling.placeGaussian t x)).symm.trans (integral_haar hx hs)

end Proofs.Beal.ElevenWeilRadialMeasure
