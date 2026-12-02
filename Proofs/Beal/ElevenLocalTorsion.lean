module

public import Proofs.Beal.ElevenCurveLocalization

/-! # No 2-torsion in the affine class group of an irreducible quintic

Let `k` be a field with `2 ≠ 0` and `f = X⁵ − c` irreducible over `k`. On the
coordinate ring `A = k[X][y]/(y² − f)` every ideal class `P` with `P² = 1` is trivial.

Proof (B55 `LOCAL.md` §2). Write `P = [I]` with `I = (u, y − v)` reduced
(`u` monic, `deg u ≤ 2`, `u ∣ f − v²`). Since `f` is irreducible of degree 5,
`u` and `v` are coprime and the relative norm of `I` is `(u)`. If `I² = (h)` then
`N(h) ~ u²` has degree `≤ 4`, while `N(a + b y) = a² − b² f` has degree `≥ 5`
when `b ≠ 0`. So `h = a ∈ k[X]` with `a ~ u`, and `I² = (u) = I·σI`. Cancelling
`I` gives `I = σI`, so `2v ∈ I` and `u ∈ I`, whence `1 ∈ I`.

The instance at the dyadic completion is `localClassGroup_no_two_torsion`; it is the
`tors` field of B55's `LocalHalving`.
-/

@[expose] public section

namespace Proofs.Beal.ElevenLocalTorsion

open Polynomial ElevenAffineRing ElevenMumfordReduce
open scoped nonZeroDivisors

variable {k : Type*} [Field k] {c : k}

local notation "ι" => algebraMap k[X] (CoordinateRing c)

/-- The two Mumford ideals of the repository agree. -/
theorem halvingIdeal_eq (u v : k[X]) :
    ElevenHalvingIdeals.mumfordIdeal (branchPolynomial c) u v = mumfordIdeal c u v := rfl

/-- Every ideal class has a reduced Mumford representative, over any field. -/
theorem exists_reduced_representative [IsDedekindDomain (CoordinateRing c)]
    (M : ClassGroup (CoordinateRing c)) :
    ∃ u v : k[X], u.Monic ∧ u.natDegree ≤ 2 ∧ v.degree < u.degree ∧
      u ∣ v ^ 2 - branchPolynomial c ∧ M = mumfordClass c u v := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective M
  obtain ⟨h, u, v, hh, hu, hv, hd, hI⟩ :=
    ElevenMumfordForm.exists_mumford_form (I : Ideal (CoordinateRing c))
      (nonZeroDivisors.coe_ne_zero I)
  have hM : ClassGroup.mk0 I = mumfordClass c u v := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨1, ι h, one_ne_zero, fun hz => hh (congrArg QuadraticAlgebra.re hz), ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul]
    exact hI
  obtain ⟨p, q, hp, hd', hq, hpq, he⟩ := mumfordClass_normal_form (c := c) u v hu hd hv
  exact ⟨p, q, hp, hd', hq, hpq, hM.trans he⟩

/-- A reduced Mumford ideal whose square is principal is the unit ideal. -/
theorem mumfordIdeal_eq_top_of_sq_principal [IsDedekindDomain (CoordinateRing c)]
    (h2 : (2 : k) ≠ 0) (hirr : Irreducible (branchPolynomial c)) {u v : k[X]}
    (hu : u.Monic) (hd : u.natDegree ≤ 2) (hv : u ∣ v ^ 2 - branchPolynomial c)
    (hP : (mumfordIdeal c u v ^ 2).IsPrincipal) : mumfordIdeal c u v = ⊤ := by
  set I := mumfordIdeal c u v with hIdef
  have degF : (branchPolynomial c).natDegree = 5 := natDegree_X_pow_sub_C (n := 5) _
  have hv' : u ∣ branchPolynomial c - v ^ 2 := by
    simpa only [neg_sub] using dvd_neg.mpr hv
  obtain ⟨w, hw⟩ := hv'
  have huv : IsCoprime u v := ElevenReducedHalving.isCoprime_pair
    (ElevenReducedHalving.isCoprime_branch hirr hu.ne_zero (by omega)) ⟨w, hw⟩
  -- the relative norm of `I` is `(u)`
  have hN : Ideal.relNorm k[X] I = Ideal.span {u} := by
    rw [hIdef, ← halvingIdeal_eq]
    exact ElevenMumfordKummer.mumford_relNorm h2 huv ⟨w, hw⟩
  obtain ⟨z, hz⟩ := hP
  have hz' : I ^ 2 = Ideal.span {z} := hz
  have hnorm : Ideal.span {u ^ 2} = Ideal.span {z.norm} := by
    have h1 := congrArg (Ideal.relNorm k[X]) hz'
    rw [map_pow, hN, Ideal.span_singleton_pow, Ideal.relNorm_singleton,
      Algebra.intNorm_eq_norm, Algebra.norm_quadraticAlgebra_apply] at h1
    exact h1
  have hass : Associated (u ^ 2) z.norm := Ideal.span_singleton_eq_span_singleton.mp hnorm
  have hdeg : z.norm.natDegree = 2 * u.natDegree := by
    rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hass), natDegree_pow]
  -- the generator lies in `k[X]`
  have him : z.im = 0 := by
    by_contra hi
    have := ElevenAffineNorm.natDegree_norm_of_im_ne_zero (c := c) z hi
    omega
  have hzre : z = ι z.re := QuadraticAlgebra.ext rfl (by simpa using him)
  have hzn : z.norm = z.re ^ 2 := by
    rw [ElevenAffineNorm.norm_formula (c := c), him]
    ring
  rw [hzn] at hass
  have hau : Associated u z.re :=
    associated_of_dvd_dvd
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hass.dvd)
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hass.symm.dvd)
  have hsq : I * I = Ideal.span {ι u} := by
    rw [← pow_two, hz', hzre]
    exact Ideal.span_singleton_eq_span_singleton.mpr (hau.map ι).symm
  -- cancel `I` against `I · σI = (u)`
  have hconj : I * conjIdeal I = Ideal.span {ι u} :=
    mumfordIdeal_mul_conj hirr.squarefree h2 hw.symm
  have hI0 : I ≠ ⊥ := mumfordIdeal_ne_bot u v
  have hσ : I = mumfordIdeal c u (-v) := by
    rw [← conjIdeal_mumfordIdeal]
    exact mul_left_cancel₀ hI0 (hsq.trans hconj.symm)
  -- `2v` and `u` lie in `I`
  have hm1 : ordinate c - ι v ∈ I := Ideal.subset_span (by simp)
  have hm2 : ordinate c - ι (-v) ∈ I := by
    rw [hσ]
    exact Ideal.subset_span (by simp)
  have hmu : ι u ∈ I := Ideal.subset_span (by simp)
  have h2v : ι v * 2 ∈ I := by
    have := I.sub_mem hm1 hm2
    convert I.neg_mem this using 1
    rw [map_neg]
    ring
  obtain ⟨s, t, hst⟩ := huv
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  have he : (1 : CoordinateRing c) =
      ι s * ι u + (ι t * ι (C (2⁻¹ : k))) * (ι v * 2) := by
    have h := half_mul_two (c := c) h2
    have h' : ι s * ι u + ι t * ι v = 1 := by
      simpa only [map_add, map_mul, map_one] using congrArg ι hst
    linear_combination -h' - ι t * ι v * h
  rw [he]
  exact I.add_mem (I.mul_mem_left _ hmu) (I.mul_mem_left _ h2v)

/-- **No 2-torsion.** Over any field with `2 ≠ 0` on which `X⁵ − c` is irreducible, the
affine class group of `y² = X⁵ − c` has no element of order two. -/
theorem classGroup_no_two_torsion [IsDedekindDomain (CoordinateRing c)]
    (h2 : (2 : k) ≠ 0) (hirr : Irreducible (branchPolynomial c)) :
    ∀ P : ClassGroup (CoordinateRing c), P ^ 2 = 1 → P = 1 := by
  intro P hP
  obtain ⟨u, v, hu, hd, -, hv, rfl⟩ := exists_reduced_representative P
  have hP' : ClassGroup.mk0 (⟨mumfordIdeal c u v, mumfordIdeal_mem_nonZeroDivisors u v⟩ ^ 2 :
      (Ideal (CoordinateRing c))⁰) = 1 := by
    rw [map_pow]
    exact hP
  rw [ClassGroup.mk0_eq_one_iff] at hP'
  have htop := mumfordIdeal_eq_top_of_sq_principal h2 hirr hu hd hv hP'
  rw [mumfordClass, ClassGroup.mk0_eq_one_iff]
  change (mumfordIdeal c u v).IsPrincipal
  rw [htop]
  exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩

local notation "c₀" => elevenCurveConstant
local notation "j₂" => ElevenDyadicCompletion.embed

local instance : IsDedekindDomain (CoordinateRing (j₂ c₀)) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (by
    have h := ElevenDyadicCompletion.embed.injective.ne ElevenAffinePoints.elevenCurveConstant_ne_zero
    simpa only [map_zero] using h)

/-- **B66.** The local class group `J₂` (the affine class group of the C3 curve over the
dyadic completion of `K`) has no 2-torsion. This is the `tors` field of B55's
`LocalHalving`. -/
theorem localClassGroup_no_two_torsion :
    ∀ P : ClassGroup (CoordinateRing (ElevenDyadicCompletion.embed elevenCurveConstant)),
      P ^ 2 = 1 → P = 1 :=
  classGroup_no_two_torsion two_ne_zero ElevenLocalBranch.branch_irreducible

/-- Every class of order dividing a power of two in `J₂` is trivial. -/
theorem localClassGroup_eq_one_of_pow_two_pow :
    ∀ (j : ℕ) (P : ClassGroup (CoordinateRing (ElevenDyadicCompletion.embed elevenCurveConstant))),
      P ^ (2 ^ j : ℕ) = 1 → P = 1
  | 0, P, h => by simpa using h
  | j + 1, P, h => by
    apply localClassGroup_no_two_torsion
    apply localClassGroup_eq_one_of_pow_two_pow j
    rw [← pow_mul, ← pow_succ']
    exact h

end Proofs.Beal.ElevenLocalTorsion

/-! The statement fills the `tors` field of B55's `LocalHalving` verbatim. -/
section Check

open Proofs.Beal Proofs.Beal.ElevenCurveLocalization Proofs.Beal.ElevenDyadicCompletion
  Proofs.Beal.ElevenAffineRing

local notation "J₂" => ClassGroup (CoordinateRing (embed elevenCurveConstant))

example : ∀ P : J₂, P ^ 2 = 1 → P = 1 := ElevenLocalTorsion.localClassGroup_no_two_torsion

end Check

#print axioms Proofs.Beal.ElevenLocalTorsion.classGroup_no_two_torsion
#print axioms Proofs.Beal.ElevenLocalTorsion.localClassGroup_no_two_torsion
#print axioms Proofs.Beal.ElevenLocalTorsion.localClassGroup_eq_one_of_pow_two_pow
