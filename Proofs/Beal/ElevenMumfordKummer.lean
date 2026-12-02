module

public import Proofs.Beal.ElevenKummerHom
public import Proofs.Beal.ElevenAffinePoints
public import Proofs.Beal.ElevenHalvingIdeals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Relative norms and Kummer values of Mumford ideals -/

@[expose] public section

namespace Proofs.Beal.ElevenMumfordKummer

open Polynomial ElevenAffineRing ElevenBranchSymbol ElevenHalvingIdeals ElevenSelmerUnits
open scoped nonZeroDivisors
open QuadraticAlgebra hiding C

variable {k : Type*} [Field k] {c : k} {u v : k[X]}

/-- Substitution of y = v in the algebra modulo u, when v² is the branch polynomial modulo u. -/
private noncomputable def reduceAtPair (hv : u ∣ branchPolynomial c - v^2) :
    CoordinateRing c →+* AdjoinRoot u where
  toFun z := AdjoinRoot.mk u (z.re + v*z.im)
  map_zero' := by simp
  map_one' := by simp
  map_add' z t := by simp; ring
  map_mul' z t := by
    have he : AdjoinRoot.mk u (branchPolynomial c) = (AdjoinRoot.mk u v)^2 := by
      have h := AdjoinRoot.mk_eq_zero.mpr hv
      rwa [map_sub, map_pow, sub_eq_zero] at h
    simp only [re_mul, im_mul, zero_mul, add_zero, map_add, map_mul, he]
    ring

private theorem mumford_le_ker (hv : u ∣ branchPolynomial c - v^2) :
    mumfordIdeal (branchPolynomial c) u v ≤ RingHom.ker (reduceAtPair hv) := by
  apply Ideal.span_le.mpr
  intro z hz
  rcases hz with h | h
  · subst z
    change AdjoinRoot.mk u (u + v*0) = 0
    simp
  · rcases h with rfl
    change AdjoinRoot.mk u ((0-v) + v*(1-0)) = 0
    simp

/-- For a pair coprime at the branch locus, its function norms generate exactly (u). -/
theorem mumford_norm_span (h2 : (2 : k) ≠ 0) (huv : IsCoprime u v)
    (hv : u ∣ branchPolynomial c - v^2) :
    Ideal.span (QuadraticAlgebra.norm '' (mumfordIdeal (branchPolynomial c) u v :
      Set (CoordinateRing c))) = Ideal.span {u} := by
  let M := mumfordIdeal (branchPolynomial c) u v
  let N := Ideal.span (QuadraticAlgebra.norm '' (M : Set (CoordinateRing c)))
  let U : CoordinateRing c := ⟨u, 0⟩
  let V : CoordinateRing c := ⟨-v, 1⟩
  have hU : U ∈ M := Ideal.subset_span (Set.mem_insert _ _)
  have hV : V ∈ M := by
    have : ordinate c - algebraMap k[X] (CoordinateRing c) v ∈ M :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    convert this using 1
    apply QuadraticAlgebra.ext <;> simp [V, ordinate]
  have hm (z : CoordinateRing c) (hz : z ∈ M) : z.norm ∈ N := Ideal.subset_span ⟨z,hz,rfl⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    have hz' : AdjoinRoot.mk u (z.re + v*z.im) = 0 := mumford_le_ker hv hz
    have he : z.norm = (z.re + v*z.im)*(z.re-v*z.im) -
        (branchPolynomial c - v^2)*z.im^2 := by rw [ElevenAffineNorm.norm_formula]; ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (AdjoinRoot.mk_eq_zero.mp hz') _)
      (dvd_mul_of_dvd_left hv _)
  · rw [Ideal.span_singleton_le_iff_mem]
    have hu2 : u*u ∈ N := by
      simpa [ElevenAffineNorm.norm_formula, U, pow_two] using hm U hU
    have he : (U+V).norm - U.norm - V.norm = C (-(2:k)) * (v*u) := by
      simp only [ElevenAffineNorm.norm_formula, re_add, im_add, U, V, map_neg, map_ofNat]
      ring
    have hd := N.sub_mem (N.sub_mem (hm (U+V) (M.add_mem hU hV)) (hm U hU)) (hm V hV)
    rw [he] at hd
    have hvu : v*u ∈ N := by
      simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr h2), map_one, one_mul]
        using N.mul_mem_left (C (-(2:k))⁻¹) hd
    obtain ⟨s,t,hst⟩ := huv
    have hb : u = s*(u*u)+t*(v*u) := by linear_combination -u*hst
    exact (congrArg (· ∈ N) hb).mpr (N.add_mem (N.mul_mem_left s hu2) (N.mul_mem_left t hvu))

/-- The relative arithmetic norm of a coprime Mumford ideal is its first polynomial. -/
theorem mumford_relNorm [IsDedekindDomain (CoordinateRing c)] (h2 : (2 : k) ≠ 0)
    (huv : IsCoprime u v) (hv : u ∣ branchPolynomial c - v^2) :
    Ideal.relNorm k[X] (mumfordIdeal (branchPolynomial c) u v) = Ideal.span {u} := by
  rw [Ideal.relNorm_apply, Algebra.intNorm_eq_norm]
  simpa only [Algebra.norm_quadraticAlgebra_apply] using mumford_norm_span h2 huv hv

variable [Fact (Irreducible (branchPolynomial c))]

/-- The signed branch unit of the first polynomial in a Mumford pair. -/
noncomputable def mumfordUnit (p : k[X]) (hp : p ≠ 0) : (AdjoinRoot (branchPolynomial c))ˣ :=
  symbol (branchPolynomial c) ⟨p, mem_nonZeroDivisors_of_ne_zero hp⟩

theorem mumfordUnit_val (hu : u.Monic) (hd : u.natDegree < 5) :
    (mumfordUnit (c := c) u hu.ne_zero : AdjoinRoot (branchPolynomial c)) =
      (-1)^u.natDegree * AdjoinRoot.mk (branchPolynomial c) u := by
  have hnd : ¬branchPolynomial c ∣ u := by
    intro hdv
    have h := natDegree_le_of_dvd hdv hu.ne_zero
    rw [branchPolynomial, natDegree_X_pow_sub_C] at h
    omega
  rw [mumfordUnit, symbol_of_not_dvd _ _ hnd, signedValue, hu.leadingCoeff, map_one, div_one]

/-- The class-group Kummer homomorphism evaluates a Mumford ideal through its first polynomial. -/
theorem mumfordKummerTo [IsDedekindDomain (CoordinateRing c)] {L : Type*} [Field L]
    (ℓ : AdjoinRoot (branchPolynomial c) →+* L) (h2 : (2 : k) ≠ 0)
    (hu : u ≠ 0) (huv : IsCoprime u v) (hv : u ∣ branchPolynomial c - v^2) :
    ElevenKummerHom.kummerHomTo c ℓ (ClassGroup.mk0
      ⟨mumfordIdeal (branchPolynomial c) u v, mem_nonZeroDivisors_of_ne_zero
        (mumfordIdeal_ne_bot (branchPolynomial c) v hu)⟩) =
        squareClass L (Units.map ℓ.toMonoidHom (mumfordUnit (c := c) u hu)) :=
  ElevenKummerHom.kummerHomTo_mk0_of_relNorm c ℓ _ _ (mumford_relNorm h2 huv hv)

end Proofs.Beal.ElevenMumfordKummer
