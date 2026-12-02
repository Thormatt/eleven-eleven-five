module

public import Proofs.Beal.ElevenChartKummer
public import Proofs.Beal.ElevenMumfordReduce

/-! # The two-point chart at a disk divisor

Two affine points with distinct first coordinates give a Mumford ideal by
multiplying their linear factors and interpolating their second coordinates.
-/

@[expose] public section

namespace Proofs.Beal.ElevenChartPoints

open Polynomial ElevenAffineRing ElevenAffinePoints ElevenHalvingIdeals

variable {k : Type*} [Field k]

/-- The line interpolating both ordinates. -/
noncomputable def chord (x₀ y₀ x₁ y₁ : k) : k[X] :=
  C y₀ + C ((y₁ - y₀) / (x₁ - x₀)) * (X - C x₀)

private theorem chord_left (x₀ y₀ x₁ y₁ : k) : (chord x₀ y₀ x₁ y₁).eval x₀ = y₀ := by
  simp [chord]

private theorem chord_right {x₀ x₁ : k} (h : x₀ ≠ x₁) (y₀ y₁ : k) :
    (chord x₀ y₀ x₁ y₁).eval x₁ = y₁ := by
  simp [chord, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]

private theorem span_pairs_mul {S : Type*} [CommRing S] (a b y : S) (h : IsCoprime a b) :
    (Ideal.span {a,y} : Ideal S) * Ideal.span {b,y} = Ideal.span {a*b,y} := by
  let J : Ideal S := Ideal.span {a*b,y}
  have hab : a*b ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    rintro z (rfl | rfl | rfl | rfl)
    · exact hab
    · exact J.mul_mem_left _ hy
    · exact J.mul_mem_right _ hy
    · exact J.mul_mem_left _ hy
  · apply Ideal.span_le.mpr
    have haI : a ∈ (Ideal.span {a,y} : Ideal S) := Ideal.subset_span (by simp)
    have hbI : b ∈ (Ideal.span {b,y} : Ideal S) := Ideal.subset_span (by simp)
    have haY : y ∈ (Ideal.span {a,y} : Ideal S) := Ideal.subset_span (by simp)
    have hbY : y ∈ (Ideal.span {b,y} : Ideal S) := Ideal.subset_span (by simp)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · subst z
      exact Ideal.mul_mem_mul haI hbI
    · have he := Set.mem_singleton_iff.mp hz
      subst z
      obtain ⟨s,t,hst⟩ := h
      have ht : y = s*(a*y) + t*(y*b) := by linear_combination -y*hst
      have hm : s*(a*y) + t*(y*b) ∈ (Ideal.span {a,y} : Ideal S) * Ideal.span {b,y} :=
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul haI hbY))
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul haY hbI))
      rwa [← ht] at hm

private theorem pointIdeal_eq_interpolant {c x y : k} (h : y^2 = x^5-c) {v : k[X]}
    (hv : v.eval x = y) :
    pointIdeal h = mumfordIdeal (branchPolynomial c) (X - C x) v := by
  have hspan : pointIdeal h = ElevenMumfordReduce.mumfordIdeal c (X-C x) (C y) := by
    rw [pointIdeal_eq_span]
    unfold ElevenMumfordReduce.mumfordIdeal
    congr 1
    congr 1
    congr 1
    apply QuadraticAlgebra.ext <;> simp [ordinate]
  rw [hspan]
  change ElevenMumfordReduce.mumfordIdeal c _ _ = ElevenMumfordReduce.mumfordIdeal c _ _
  apply (ElevenMumfordReduce.mumfordIdeal_congr _).symm
  simpa [hv] using (X_sub_C_dvd_sub_C_eval (a := x) (p := v))

/-- The product of two distinct-abscissa affine point ideals is the ideal of
the monic quadratic and their common interpolation line. -/
theorem pointIdeal_mul_eq_mumford {c x₀ y₀ x₁ y₁ : k}
    (h₀ : y₀^2 = x₀^5-c) (h₁ : y₁^2 = x₁^5-c) (h : x₀ ≠ x₁) :
    pointIdeal h₀ * pointIdeal h₁ =
      mumfordIdeal (branchPolynomial c) ((X-C x₀)*(X-C x₁)) (chord x₀ y₀ x₁ y₁) := by
  rw [pointIdeal_eq_interpolant h₀ (chord_left x₀ y₀ x₁ y₁),
    pointIdeal_eq_interpolant h₁ (chord_right h y₀ y₁)]
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  simp only [mumfordIdeal, map_mul]
  exact span_pairs_mul _ _ _ (hcop.map (algebraMap k[X] (CoordinateRing c)))

/-- The interpolated pair satisfies the Mumford divisibility relation. -/
theorem chord_dvd {c x₀ y₀ x₁ y₁ : k}
    (h₀ : y₀^2 = x₀^5-c) (h₁ : y₁^2 = x₁^5-c) (h : x₀ ≠ x₁) :
    (X-C x₀)*(X-C x₁) ∣ branchPolynomial c - (chord x₀ y₀ x₁ y₁)^2 := by
  apply (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).mul_dvd
  · exact dvd_iff_isRoot.mpr (by simp [IsRoot, branchPolynomial, chord_left, h₀])
  · exact dvd_iff_isRoot.mpr (by simp [IsRoot, branchPolynomial, chord_right h, h₁])

private theorem trace_difference_ne_zero : (2-realTraceElement) ≠ 0 := by
  intro he
  exact elevenCurveConstant_ne_zero (by simp [elevenCurveConstant, he])

/-- For a nonzero disk parameter with odd denominator, its abscissa is distinct
from the central point. The second rational possibility would be z = −1/2. -/
theorem disk_abscissa_ne_one (u : ElevenRealField) (z : ℚ) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1)
    (hz : z ≠ 0) : u ≠ 1 := by
  rintro rfl
  have hprod : (2-realTraceElement) * (2*(z : ElevenRealField)) *
      (2*(z : ElevenRealField)+1) = 0 := by simpa using h
  have nz : (z : ElevenRealField) ≠ 0 := by exact_mod_cast hz
  have hlast := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero trace_difference_ne_zero (mul_ne_zero (by norm_num) nz))
  have hr : 2*z+1 = 0 := by exact_mod_cast hlast
  have he : z = -1/2 := by linarith
  subst z
  exact hd (by decide +kernel)

open ElevenDyadicCompletion ElevenCurveLocalization ElevenChartKummer ElevenReducedHalving

local notation "F₂" => branchPolynomial (embed elevenCurveConstant)

local instance : IsDedekindDomain (CoordinateRing (embed elevenCurveConstant)) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (by
    simpa only [map_zero] using embed.injective.ne elevenCurveConstant_ne_zero)

/-- First coordinate in the localized monic model. -/
noncomputable def diskX (u : ElevenRealField) : LocalField :=
  embed ((2-realTraceElement)*u)

/-- Second coordinate in the localized monic model. -/
noncomputable def diskY (z : ℚ) : LocalField :=
  embed ((2-realTraceElement)^3 * (1+4*(z : ElevenRealField)) / 2)

/-- The ordinate interpolating the embedded central point and the embedded disk point. -/
noncomputable def diskChord (u : ElevenRealField) (z : ℚ) : LocalField[X] :=
  chord (diskX 1) (diskY 0) (diskX u) (diskY z)

noncomputable def centerClass : ClassGroup (CoordinateRing (embed elevenCurveConstant)) :=
  embeddedPointClass (eleven_monic_point_of_disk 1 0 (by norm_num))

private theorem diskX_ne_center {u : ElevenRealField} (hu : u ≠ 1) : diskX 1 ≠ diskX u := by
  intro he
  exact hu ((mul_left_cancel₀ trace_difference_ne_zero (embed.injective he)).symm)

private theorem diskEquation (u : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1) :
    diskY z ^ 2 = diskX u ^ 5 - embed elevenCurveConstant :=
  map_point_equation embed _ (eleven_monic_point_of_disk u z h)

/-- At e₂ = 0 the two chart abscissas are the center and the given disk point. -/
theorem chartU_disk (u : ElevenRealField) :
    chartU (embed u - 1) 0 = (X-C (diskX 1))*(X-C (diskX u)) := by
  simp only [chartU, diskX, pi, map_mul, map_one, map_sub, mul_one, mul_zero,
    map_zero, add_zero]
  ring

/-- Compatibility of the actual two-point chart ordinate with its abscissa. -/
theorem diskChord_dvd (u : ElevenRealField) (z : ℚ) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1)
    (hz : z ≠ 0) : chartU (embed u - 1) 0 ∣ F₂ - (diskChord u z)^2 := by
  rw [chartU_disk]
  exact chord_dvd (diskEquation 1 0 (by norm_num)) (diskEquation u z h)
    (diskX_ne_center (disk_abscissa_ne_one u z hd h hz))

/-- Localization of the disk point minus the center is the two-point chart class
for the interpolating line, normalized by the square of the central point class. -/
theorem elevenLocalize_disk_eq_chartClass (u : ElevenRealField) (z : ℚ) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1)
    (hz : z ≠ 0) :
    elevenLocalize (ElevenDiskKummer.diskDivisor u z h) =
      chartClass (embed u - 1) 0 (diskChord u z) centerClass := by
  have hi : centerClass * embeddedPointClass (eleven_monic_point_of_disk u z h) =
      ClassGroup.mk0 (mumfordNonzero F₂ (chartU (embed u-1) 0) (diskChord u z)
        (chartU_monic _ _).ne_zero) := by
    unfold centerClass embeddedPointClass
    rw [← _root_.map_mul]
    apply congrArg ClassGroup.mk0
    apply Subtype.ext
    change pointIdeal (diskEquation 1 0 (by norm_num)) * pointIdeal (diskEquation u z h) =
      mumfordIdeal F₂ (chartU (embed u-1) 0) (diskChord u z)
    rw [chartU_disk]
    exact pointIdeal_mul_eq_mumford _ _ (diskX_ne_center (disk_abscissa_ne_one u z hd h hz))
  rw [elevenLocalize_disk, chartClass, ← hi]
  change _ / centerClass = centerClass * _ / centerClass ^ 2
  rw [mul_comm centerClass, sq, mul_div_mul_right_eq_div]

/-- The localized disk divisor has the actual dyadic chart symbol at (u−1,0). -/
theorem elevenLocalKummer_disk_eq_phi (u : ElevenRealField) (z : ℚ) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1)
    (hz : z ≠ 0) :
    elevenLocalKummer (elevenLocalize (ElevenDiskKummer.diskDivisor u z h)) =
      ElevenSelmerUnits.squareClass LocalBranchField
        (Units.mk0 (phi (embed u-1) 0) (phi_ne_zero _ _)) := by
  rw [elevenLocalize_disk_eq_chartClass u z hd h hz]
  exact chartClass_kummer _ _ _ _ (diskChord_dvd u z hd h hz)

end Proofs.Beal.ElevenChartPoints
