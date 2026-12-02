module

public import Proofs.Beal.ElevenHalvingPolynomials
public import Proofs.Beal.ElevenHalvingIdeals
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Halving the ideal class of a reduced Mumford pair

An actual square root in the branch field yields a polynomial certificate.
When its scalar is zero the Mumford ideal is itself an ideal square. When
the scalar is nonzero a principal ideal gives the inverse square root.
-/

@[expose] public section

namespace Proofs.Beal.ElevenReducedHalving

open Polynomial
open scoped nonZeroDivisors

variable {k : Type*} [Field k]

theorem degree_sign_sq (n : ℕ) : ((-1 : k[X]) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp

/-- A lower-degree nonzero polynomial is prime to the irreducible branch polynomial. -/
theorem isCoprime_branch {f p : k[X]} (hf : Irreducible f) (hp : p ≠ 0)
    (hd : p.natDegree < f.natDegree) : IsCoprime f p :=
  (hf.isCoprime_or_dvd p).resolve_right fun h => hp (eq_zero_of_dvd_of_natDegree_lt h hd)

theorem isCoprime_pair {f u v : k[X]} (hfu : IsCoprime f u) (hv : u ∣ f - v^2) :
    IsCoprime u v := by
  apply isRelPrime_iff_isCoprime.mp
  intro d hdu hdv
  have hdf : d ∣ f := by
    simpa using dvd_add (hdu.trans hv) (dvd_pow hdv (by decide : 2 ≠ 0))
  exact hfu.isUnit_of_dvd' hdf hdu

theorem isCoprime_certificate {f u a w : k[X]} {b : k} (hfw : IsCoprime f w) (hb : b ≠ 0)
    (hnorm : a^2 - C (b^2)*f = (-1)^u.natDegree*u*w^2) : IsCoprime a w := by
  apply isRelPrime_iff_isCoprime.mp
  intro d hda hdw
  have hd : d ∣ C (b^2)*f := by
    have he : C (b^2)*f = a^2 - ((-1)^u.natDegree*u*w^2) := by rw [← hnorm]; ring
    rw [he]
    exact dvd_sub (dvd_pow hda (by decide : 2 ≠ 0))
      (dvd_mul_of_dvd_right (dvd_pow hdw (by decide : 2 ≠ 0)) _)
  have hu : IsUnit (C (b^2) : k[X]) := (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hb)).map C
  exact hfw.isUnit_of_dvd' (hu.dvd_mul_left.mp hd) hdw

/-- In the zero-scalar case the monic degree-two polynomial is the square of a monic linear. -/
theorem exists_monic_linear_square {u a w : k[X]} (hu : u.Monic)
    (hd : u.natDegree = 1 ∨ u.natDegree = 2) (hw : w ≠ 0)
    (hnorm : a^2 = (-1)^u.natDegree*u*w^2) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = 1 ∧ u = g^2 := by
  have hdvd : w^2 ∣ a^2 := hnorm ▸ dvd_mul_left _ _
  have hdvd' : w ∣ a := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hdvd
  obtain ⟨t, hat⟩ := hdvd'
  have ht : t^2 = (-1)^u.natDegree * u := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    calc
      t^2 * w^2 = a^2 := by rw [hat, mul_pow, mul_comm]
      _ = _ := hnorm
  have hdeg := congrArg natDegree ht
  rw [natDegree_pow, natDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hu.ne_zero,
    natDegree_pow, natDegree_neg, natDegree_one] at hdeg
  have hu2 : u.natDegree = 2 := by omega
  have ht1 : t.natDegree = 1 := by omega
  rw [hu2] at ht
  simp only [neg_one_sq, one_mul] at ht
  have hl : t.leadingCoeff ^ 2 = 1 := by simpa [hu.leadingCoeff] using congrArg leadingCoeff ht
  rcases sq_eq_one_iff.mp hl with h | h
  · exact ⟨t, h, ht1, ht.symm⟩
  · refine ⟨-t, ?_, by simpa using ht1, ?_⟩
    · change (-t).leadingCoeff = 1
      simp [h]
    · simpa using ht.symm

/-- A square value in the root field lifts to the polynomial congruence used by the certificate. -/
theorem exists_square_representative {f u : k[X]}
    (hs : IsSquare ((-1 : AdjoinRoot f)^u.natDegree * AdjoinRoot.mk f u)) :
    ∃ s : k[X], f ∣ s^2 - (-1)^u.natDegree*u := by
  obtain ⟨r, hr⟩ := hs
  obtain ⟨s, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨s, AdjoinRoot.mk_eq_zero.mp ?_⟩
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, sub_eq_zero]
  simpa [pow_two] using hr.symm

/-- A principal product of an ideal and the square of a second ideal
exhibits the inverse class of the second as a square root of the first. -/
theorem mk0_isSquare_of_mul_sq_principal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J : (Ideal R)⁰) {z : R} (hz : z ≠ 0)
    (h : (I : Ideal R) * (J : Ideal R)^2 = Ideal.span {z}) :
    IsSquare (ClassGroup.mk0 I) := by
  have he : ClassGroup.mk0 I = (ClassGroup.mk0 (J^2))⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨z, hz, h⟩
  refine ⟨(ClassGroup.mk0 J)⁻¹, ?_⟩
  rw [he, map_pow, ← inv_pow, pow_two]

theorem mk0_isSquare_of_eq_sq {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J : (Ideal R)⁰) (h : (I : Ideal R) = (J : Ideal R)^2) :
    IsSquare (ClassGroup.mk0 I) := by
  have he : I = J^2 := Subtype.ext h
  exact ⟨ClassGroup.mk0 J, by rw [he, map_pow, pow_two]⟩

open ElevenHalvingIdeals

variable {f : k[X]} [IsDedekindDomain (ElevenHalvingIdeals.Ring f)]

/-- The actual nonzero ideal of the Mumford pair, ready for the class-group projection. -/
noncomputable def mumfordNonzero (f u v : k[X]) [IsDedekindDomain (ElevenHalvingIdeals.Ring f)]
    (hu : u ≠ 0) : (Ideal (ElevenHalvingIdeals.Ring f))⁰ :=
  ⟨mumfordIdeal f u v, mem_nonZeroDivisors_of_ne_zero (mumfordIdeal_ne_bot f v hu)⟩

/-- A reduced, positive-degree Mumford class with a square signed value is twice an ideal class. -/
theorem positive_class_isSquare {u v : k[X]} (h2 : (2 : k) ≠ 0) (hf : f.Monic)
    (hirr : Irreducible f) (hdeg : f.natDegree = 5) (hu : u.Monic)
    (hd : u.natDegree = 1 ∨ u.natDegree = 2) (hv : u ∣ f - v^2)
    (hs : IsSquare ((-1 : AdjoinRoot f)^u.natDegree * AdjoinRoot.mk f u)) :
    IsSquare (ClassGroup.mk0 (mumfordNonzero f u v hu.ne_zero)) := by
  obtain ⟨s, hs'⟩ := exists_square_representative hs
  obtain ⟨w, a, b, hw, hwd, _, _, _, hdiv, hnorm⟩ :=
    ElevenHalvingPolynomials.exists_halving_certificate hf hirr hdeg hu hd hv hs'
  have hfu := isCoprime_branch hirr hu.ne_zero (by omega)
  have huv := isCoprime_pair hfu hv
  by_cases hb : b = 0
  · have he : a^2 = (-1)^u.natDegree*u*w^2 := by simpa [hb] using hnorm
    obtain ⟨g, hg, _, hug⟩ := exists_monic_linear_square hu hd hw he
    have hgu : g ∣ u := hug ▸ dvd_pow_self g two_ne_zero
    have hgv := huv.of_isCoprime_of_dvd_left hgu
    apply mk0_isSquare_of_eq_sq _ (mumfordNonzero f g v hg.ne_zero)
    change mumfordIdeal f u v = (mumfordIdeal f g v)^2
    rw [hug]
    exact square_halving h2 hgv (hug ▸ hv)
  · have hfw := isCoprime_branch hirr hw (by omega)
    obtain ⟨J, z, hJ, hz, he⟩ := nonzero_halving h2 hb hu.ne_zero hw huv
      (isCoprime_certificate hfw hb hnorm) hdiv hv hnorm
    exact mk0_isSquare_of_mul_sq_principal _ ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩ hz he

/-- Halving for every reduced Mumford ideal of degree at most two, including the unit ideal. -/
theorem reduced_class_isSquare {u v : k[X]} (h2 : (2 : k) ≠ 0) (hf : f.Monic)
    (hirr : Irreducible f) (hdeg : f.natDegree = 5) (hu : u.Monic)
    (hd : u.natDegree ≤ 2) (hv : u ∣ f - v^2)
    (hs : IsSquare ((-1 : AdjoinRoot f)^u.natDegree * AdjoinRoot.mk f u)) :
    IsSquare (ClassGroup.mk0 (mumfordNonzero f u v hu.ne_zero)) := by
  by_cases hd0 : u.natDegree = 0
  · have hu1 : u = 1 := hu.natDegree_eq_zero.mp hd0
    have htop : mumfordIdeal f u v = ⊤ := by
      rw [hu1, mumfordIdeal, map_one]
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      exact Ideal.subset_span (by simp)
    have hone : mumfordNonzero f u v hu.ne_zero = 1 := by
      apply Subtype.ext
      change mumfordIdeal f u v = (1 : Ideal (ElevenHalvingIdeals.Ring f))
      exact htop.trans Ideal.one_eq_top.symm
    rw [hone, map_one]
    exact ⟨1, by simp⟩
  · exact positive_class_isSquare h2 hf hirr hdeg hu (by omega) hv hs

end Proofs.Beal.ElevenReducedHalving
