module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Certifying principal prime ideals by polynomial witnesses

A root of F in a residue field of size q is a common root of F and X^q−X.
Divisibility by their gcd therefore certifies coverage by a finite family
of numerator polynomials. An integral witness in the prime ideal generates
it if its positive absolute element norm is at most the norm of the ideal.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWitnessCoverage

open Polynomial NumberField IsDedekindDomain
open scoped NumberField

/-- A gcd divisibility certificate covers every common root in every extension field.
The indexing finset may be empty. -/
theorem exists_vanishing_witness {k E ι : Type*} [Field k] [DecidableEq k] [Field E]
    (φ : k →+* E) (r : E) (F : k[X]) (q : ℕ) (s : Finset ι) (N : ι → k[X])
    (hF : F.eval₂ φ r = 0) (hr : r^q = r)
    (hcover : GCDMonoid.gcd F (X^q-X) ∣ ∏ i ∈ s, N i) :
    ∃ i ∈ s, (N i).eval₂ φ r = 0 := by
  let G : k[X] := X^q-X
  have hG : G.eval₂ φ r = 0 := by simp [G, hr]
  have hg := eval₂_gcd_eq_zero hF hG
  have hd : EuclideanDomain.gcd F G ∣ GCDMonoid.gcd F G :=
    dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨Q,hQ⟩ := hd.trans hcover
  let ev := Polynomial.eval₂RingHom φ r
  have he := congrArg ev hQ
  rw [map_prod, map_mul] at he
  change _ = (EuclideanDomain.gcd F G).eval₂ φ r * _ at he
  rw [hg, zero_mul] at he
  exact Finset.prod_eq_zero_iff.mp he

variable {L : Type*} [Field L] [NumberField L]
local notation "O" => 𝓞 L

/-- If a nonzero element of P has absolute norm at most the ideal norm, it generates P. -/
theorem span_eq_of_mem_of_norm_le (P : HeightOneSpectrum O) {a : O} (ha : a ∈ P.asIdeal)
    (hpos : 0 < (Algebra.norm ℤ a).natAbs) (hle : (Algebra.norm ℤ a).natAbs ≤ P.asIdeal.absNorm) :
    Ideal.span {a} = P.asIdeal := by
  have haP : Ideal.span {a} ≤ P.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr ha
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr haP
  have hnorm : (Algebra.norm ℤ a).natAbs = P.asIdeal.absNorm * J.absNorm := by
    rw [← Ideal.absNorm_span_singleton, hJ, map_mul]
  have heq : (Algebra.norm ℤ a).natAbs = P.asIdeal.absNorm :=
    le_antisymm hle (Nat.le_of_dvd hpos ⟨_,hnorm⟩)
  have hone : J.absNorm = 1 := by
    apply mul_left_cancel₀ (show P.asIdeal.absNorm ≠ 0 by omega)
    simpa only [mul_one, ← hnorm] using heq
  rw [hJ, Ideal.absNorm_eq_one_iff.mp hone, Ideal.mul_top]

/-- Reduce an integer polynomial coefficientwise modulo the rational prime. -/
noncomputable abbrev modPrime (p : ℕ) (F : ℤ[X]) : (ZMod p)[X] := F.map (Int.castRingHom _)

/-- A finite collection of denominator-cleared witnesses in the complete integer ring
covers the prime if their reductions cover the possible residue roots of the integral element. -/
theorem prime_span_of_witness_coverage {p q : ℕ} [hp : Fact p.Prime]
    (P : HeightOneSpectrum O) (hpP : (p : O) ∈ P.asIdeal) (hq : P.asIdeal.absNorm = q)
    (b : O) (F : ℤ[X]) (hF : aeval b F = 0) {ι : Type*} (s : Finset ι)
    (N : ι → ℤ[X]) (d : ι → ℤ) (a : ι → O)
    (hden : ∀ i ∈ s, (d i : ZMod p) ≠ 0)
    (hnum : ∀ i ∈ s, aeval b (N i) = (d i : O)*a i)
    (hnorm : ∀ i ∈ s, 0 < (Algebra.norm ℤ (a i)).natAbs ∧ (Algebra.norm ℤ (a i)).natAbs ≤ q)
    (hcover : GCDMonoid.gcd (modPrime p F) (X^q-X) ∣ ∏ i ∈ s, modPrime p (N i)) :
    ∃ i ∈ s, Ideal.span {a i} = P.asIdeal := by
  classical
  let K := O ⧸ P.asIdeal
  let : P.asIdeal.IsMaximal := P.isMaximal
  let : Field K := Ideal.Quotient.field _
  let π : O →+* K := Ideal.Quotient.mk _
  have hchar : (p : K) = 0 := by
    rw [← map_natCast π p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hchar
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let : Algebra (ZMod p) K := φ.toAlgebra
  let r := π b
  have heval (T : ℤ[X]) : (modPrime p T).eval₂ φ r = π (aeval b T) := by
    exact (Polynomial.map_aeval_eq_aeval_map
      (φ := Int.castRingHom (ZMod p)) (ψ := π) (Subsingleton.elim _ _) T b).symm
  have hcard : Nat.card K = q := (Ideal.absNorm_eq_natCard _).symm.trans hq
  have hq0 : q ≠ 0 := hq ▸ (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
  have : Finite K := Nat.finite_of_card_ne_zero (hcard ▸ hq0)
  let : Fintype K := Fintype.ofFinite _
  have hr : r^q = r := by rw [← hcard, Nat.card_eq_fintype_card]; exact FiniteField.pow_card r
  obtain ⟨i,hi,he⟩ := exists_vanishing_witness φ r (modPrime p F) q s
    (fun i ↦ modPrime p (N i)) (by rw [heval, hF, map_zero]) hr hcover
  rw [heval, hnum i hi, map_mul, map_intCast] at he
  have hd : (d i : K) ≠ 0 := by
    have := φ.injective.ne (hden i hi)
    simpa only [map_intCast, map_zero] using this
  have ha := Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp he).resolve_left hd)
  obtain ⟨hpos,hle⟩ := hnorm i hi
  exact ⟨i,hi,span_eq_of_mem_of_norm_le P ha hpos (hq ▸ hle)⟩

/-- At a prime above p the residue cardinality is p to the actual residue degree.
This form does not require the residue field to be generated by the image of b. -/
theorem prime_span_of_witness_coverage_over {p : ℕ} [Fact p.Prime]
    (P : HeightOneSpectrum O) [P.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (b : O) (F : ℤ[X]) (hF : aeval b F = 0) {ι : Type*} (s : Finset ι)
    (N : ι → ℤ[X]) (d : ι → ℤ) (a : ι → O)
    (hden : ∀ i ∈ s, (d i : ZMod p) ≠ 0)
    (hnum : ∀ i ∈ s, aeval b (N i) = (d i : O)*a i)
    (hnorm : ∀ i ∈ s, 0 < (Algebra.norm ℤ (a i)).natAbs ∧
      (Algebra.norm ℤ (a i)).natAbs ≤ p^P.asIdeal.inertiaDeg ℤ)
    (hcover : GCDMonoid.gcd (modPrime p F) (X^(p^P.asIdeal.inertiaDeg ℤ)-X) ∣
      ∏ i ∈ s, modPrime p (N i)) : ∃ i ∈ s, Ideal.span {a i} = P.asIdeal := by
  have hp := (Ideal.mem_of_liesOver P.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))
  apply prime_span_of_witness_coverage P (by simpa using hp) _ b F hF s N d a hden hnum hnorm hcover
  exact (Ideal.pow_inertiaDeg p P.asIdeal).symm

end Proofs.Beal.ElevenWitnessCoverage
