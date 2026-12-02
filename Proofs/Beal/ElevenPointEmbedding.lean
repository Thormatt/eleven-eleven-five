module

public import Proofs.Beal.ElevenDiskKummer
public import Proofs.Beal.ElevenMumfordReduce

/-! # Injectivity of the affine point map into the class group

Multiplying two equal point classes by the class of the conjugate of the
second point gives a principal ideal with norm of degree two. Its generator
is therefore linear in the abscissa. The conjugate point determines its root,
so cancellation recovers equality of the two original ideals.
-/

@[expose] public section

namespace Proofs.Beal.ElevenPointEmbedding

open Polynomial ElevenAffinePoints ElevenAffineRing
open scoped nonZeroDivisors

variable {k : Type*} [Field k] {c x y : k}
local notation "A" => CoordinateRing c
local notation "ι" => algebraMap k[X] (CoordinateRing c)

private theorem point_mumford (h : y^2 = x^5-c) :
    pointIdeal h = ElevenMumfordReduce.mumfordIdeal c (X-C x) (C y) := by
  rw [pointIdeal_eq_span h, ElevenMumfordReduce.mumfordIdeal]
  have hY : (⟨-C y,1⟩ : A) = ordinate c - ι (C y) := by
    ext <;> simp [ordinate]
  rw [hY]
  rfl

private theorem point_times_conjugate (h : y^2 = x^5-c) (h' : (-y)^2 = x^5-c)
    (hf : Squarefree (branchPolynomial c)) (h2 : (2 : k) ≠ 0) :
    pointIdeal h * pointIdeal h' = Ideal.span {ι (X-C x)} := by
  have hd : X-C x ∣ branchPolynomial c-(C y)^2 := by
    rw [dvd_iff_isRoot, IsRoot]
    simp [branchPolynomial, h]
  obtain ⟨w, hw⟩ := hd
  rw [point_mumford h, point_mumford h', map_neg, ← ElevenMumfordReduce.conjIdeal_mumfordIdeal]
  exact ElevenMumfordReduce.mumfordIdeal_mul_conj hf h2 hw.symm

noncomputable def pointNonzero (h : y^2 = x^5-c) [IsDedekindDomain A] : (Ideal A)⁰ :=
  ⟨pointIdeal h, mem_nonZeroDivisors_of_ne_zero (pointIdeal_ne_zero h)⟩

/-- Two nonbranch points on a squarefree monic quintic of this form are
determined by their affine point classes. -/
theorem point_coordinates_of_classes_eq [IsDedekindDomain A] {x₁ y₁ x₂ y₂ : k}
    (h₁ : y₁^2 = x₁^5-c) (h₂ : y₂^2 = x₂^5-c)
    (hf : Squarefree (branchPolynomial c)) (hchar : (2 : k) ≠ 0)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hc : ClassGroup.mk0 (pointNonzero h₁) = ClassGroup.mk0 (pointNonzero h₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hneg : (-y₂)^2 = x₂^5-c := by simpa using h₂
  have hpair := point_times_conjugate h₂ hneg hf hchar
  have hinv : ClassGroup.mk0 (pointNonzero h₂) = (ClassGroup.mk0 (pointNonzero hneg))⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨ι (X-C x₂), ElevenMumfordReduce.algebraMap_ne_zero
      (X_sub_C_ne_zero x₂), hpair⟩
  obtain ⟨z, hz₀, hz'⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp (hc.trans hinv)
  change pointIdeal h₁ * pointIdeal hneg = Ideal.span {z} at hz'
  have hnorm := congrArg (Ideal.relNorm k[X]) hz'
  rw [map_mul, pointIdeal_relNorm h₁ (mul_ne_zero hchar hy₁),
    pointIdeal_relNorm hneg (mul_ne_zero hchar (neg_ne_zero.mpr hy₂)),
    Ideal.span_singleton_mul_span_singleton, Ideal.relNorm_singleton, Algebra.intNorm_eq_norm,
    Algebra.norm_quadraticAlgebra_apply] at hnorm
  have hdeg := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (Ideal.span_singleton_eq_span_singleton.mp hnorm).symm)
  rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
    at hdeg
  have hi : z.im = 0 := by
    by_contra hn
    rw [ElevenAffineNorm.natDegree_norm_of_im_ne_zero z hn] at hdeg
    omega
  have hdeg' : z.re.natDegree = 1 := by
    rw [ElevenAffineNorm.natDegree_norm_of_im_eq_zero z hi] at hdeg
    omega
  have hzscalar : ι z.re = z := by ext <;> simp [hi]
  have hzmem : z ∈ pointIdeal hneg := by
    apply (Ideal.mul_le_right : pointIdeal h₁ * pointIdeal hneg ≤ pointIdeal hneg)
    rw [hz']
    exact Ideal.subset_span (Set.mem_singleton _)
  have hroot : X-C x₂ ∣ z.re := by
    rw [dvd_iff_isRoot, IsRoot]
    change z.re.eval x₂ + -y₂*z.im.eval x₂ = 0 at hzmem
    simpa [hi] using hzmem
  have hscalar := associated_of_dvd_of_natDegree_le hroot (fun he ↦ hz₀
    (by rw [← hzscalar, he, map_zero])) (by simp [hdeg'])
  have hassoc := congrArg (Ideal.map ι) (Ideal.span_singleton_eq_span_singleton.mpr hscalar)
  simp only [Ideal.map_span, Set.image_singleton, hzscalar] at hassoc
  have hsame : pointIdeal h₁ = pointIdeal h₂ := by
    apply mul_right_cancel₀ (pointIdeal_ne_zero hneg)
    rw [hz', hpair, hassoc]
  have hx : (⟨X-C x₂,0⟩ : A) ∈ pointIdeal h₂ := by
    change pointEval h₂ _ = 0
    simp [pointEval]
  have hy : (⟨-C y₂,1⟩ : A) ∈ pointIdeal h₂ := by
    change pointEval h₂ _ = 0
    simp [pointEval]
  rw [← hsame] at hx hy
  change pointEval h₁ _ = 0 at hx hy
  simpa [pointEval, add_comm, ← sub_eq_add_neg, sub_eq_zero] using And.intro hx hy

local instance : IsDedekindDomain (CoordinateRing elevenCurveConstant) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ elevenCurveConstant_ne_zero

private theorem ordinate_ne_zero {x y : ElevenRealField} (h : y^2=x^5-elevenCurveConstant) :
    y ≠ 0 := by
  intro hy
  apply elevenCurve_quintic_irreducible.not_isRoot_of_natDegree_ne_one (by
    rw [natDegree_X_pow_sub_C]
    decide)
  simpa [IsRoot, hy] using h.symm

/-- Equality of affine classes on the residual curve determines both coordinates. -/
theorem elevenPointClass_eq_iff {x₁ y₁ x₂ y₂ : ElevenRealField}
    (h₁ : y₁^2 = x₁^5-elevenCurveConstant) (h₂ : y₂^2 = x₂^5-elevenCurveConstant) :
    elevenPointClass h₁ = elevenPointClass h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨point_coordinates_of_classes_eq h₁ h₂ elevenCurve_quintic_irreducible.squarefree
    (by norm_num) (ordinate_ne_zero h₁) (ordinate_ne_zero h₂), ?_⟩
  rintro ⟨rfl,rfl⟩
  rfl

/-- The central disk point is the only one whose difference class is trivial. -/
theorem diskDivisor_eq_one_iff (u : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = u^5-1) :
    ElevenDiskKummer.diskDivisor u z h = 1 ↔ u = 1 ∧ z = 0 := by
  rw [ElevenDiskKummer.diskDivisor, div_eq_one, elevenPointClass_eq_iff]
  let q := 2-realTraceElement
  have hq : q ≠ 0 := by
    intro hq
    have ht := realTrace_zero
    rw [← sub_eq_zero.mp hq] at ht
    norm_num [elevenTracePolynomial] at ht
  constructor
  · rintro ⟨hx,hy⟩
    change q*u = q*1 at hx
    have hzero : (z : ElevenRealField) = 0 := by
      change q^3*(1+4*(z : ElevenRealField))/2=q^3*(1+4*((0 : ℚ) : ElevenRealField))/2 at hy
      norm_num at hy
      have he : q^3 * (z : ElevenRealField) = 0 := by linear_combination hy/4
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hq)
    exact ⟨mul_left_cancel₀ hq hx, by exact_mod_cast hzero⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem diskDivisor_ne_one_of_ne_zero (u : ElevenRealField) {z : ℚ}
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = u^5-1)
    (hz : z ≠ 0) : ElevenDiskKummer.diskDivisor u z h ≠ 1 :=
  fun he ↦ hz ((diskDivisor_eq_one_iff u z h).mp he).2

end Proofs.Beal.ElevenPointEmbedding
