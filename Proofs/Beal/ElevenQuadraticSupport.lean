module

public import Proofs.Beal.ElevenSelmerUnits
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Parity of prime orders under a relative field norm

A prime downstairs can occur in the norm of an ideal prime only if the
upstairs prime lies over it. Thus even orders above a given place descend
through the relative norm. This applies to the root field of a quadratic
Mumford polynomial, including ramified places and fractional point coordinates.
-/

@[expose] public section

namespace Proofs.Beal.ElevenQuadraticSupport

open IsDedekindDomain UniqueFactorizationMonoid NumberField ElevenSelmerUnits
open scoped NumberField nonZeroDivisors

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
local notation "OK" => 𝓞 K
local notation "OE" => 𝓞 E

/-- Even multiplicities over one prime remain even after taking the relative ideal norm. -/
theorem idealNorm_even (p : HeightOneSpectrum OK) (I : Ideal OE) (hI : I ≠ ⊥)
    (h : ∀ q : HeightOneSpectrum OE, q.under OK = p → 2 ∣ multiplicity q.asIdeal I) :
    2 ∣ multiplicity p.asIdeal (Ideal.relNorm OK I) := by
  classical
  let F := normalizedFactors I
  have he : I = ∏ Q ∈ F.toFinset, Q^F.count Q :=
    (Ideal.prod_normalizedFactors_eq_self hI).symm.trans (Finset.prod_multiset_count _)
  rw [he, map_prod]
  suffices H : (∏ Q ∈ F.toFinset, Ideal.relNorm OK (Q^F.count Q)) ≠ 0 ∧
      2 ∣ multiplicity p.asIdeal (∏ Q ∈ F.toFinset, Ideal.relNorm OK (Q^F.count Q)) from H.2
  apply Finset.prod_induction _ (fun J : Ideal OK ↦ J ≠ 0 ∧ 2 ∣ multiplicity p.asIdeal J)
  · rintro A B ⟨ha, hA⟩ ⟨hb, hB⟩
    have hab := mul_ne_zero ha hb
    exact ⟨hab, by rw [multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime hab)]
                   exact dvd_add hA hB⟩
  · exact ⟨one_ne_zero, by simp⟩
  · intro Q hQ
    have hprime := prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ : Q ∈ normalizedFactors I)
    let q : HeightOneSpectrum OE := ⟨Q, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    let q₀ := q.under OK
    have : Q.LiesOver q₀.asIdeal := ⟨rfl⟩
    obtain ⟨n, hn⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime Q q₀.asIdeal
    rw [map_pow, hn]
    refine ⟨pow_ne_zero _ (pow_ne_zero _ q₀.ne_bot), ?_⟩
    rw [multiplicity_pow p.prime, multiplicity_pow p.prime]
    by_cases hpq : q₀ = p
    · apply dvd_mul_of_dvd_left _ _
      change 2 ∣ (normalizedFactors I).count q.asIdeal
      rw [q.count_normalizedFactors_eq_multiplicity hI]
      exact h q hpq
    · have hnd : ¬ p.asIdeal ∣ q₀.asIdeal := by
        intro hd
        have ha := (p.irreducible.dvd_irreducible_iff_associated q₀.irreducible).mp hd
        exact hpq (HeightOneSpectrum.ext (associated_iff_eq.mp ha).symm)
      simp [multiplicity_eq_zero_of_not_dvd hnd]

private theorem ord_integral {A F : Type*} [CommRing A] [IsDedekindDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] (p : HeightOneSpectrum A) {a : A} (ha : a ≠ 0)
    (x : Fˣ) (hx : (x : F) = algebraMap A F a) :
    ord p x = multiplicity p.asIdeal (Ideal.span {a}) := by
  have hv : p.valuationOfNeZero x = Multiplicative.ofAdd
      (-(multiplicity p.asIdeal (Ideal.span {a}) : ℤ)) := WithZero.coe_inj.mp (by
    rw [p.valuationOfNeZero_eq, hx, p.valuation_of_algebraMap, p.intValuation_eq_exp_neg_multiplicity ha]
    rfl)
  simp [ord,hv]

private theorem norm_integral_even (p : HeightOneSpectrum OK) (x : Eˣ) {a : OE}
    (ha : (x : E) = algebraMap OE E a)
    (h : ∀ q : HeightOneSpectrum OE, q.under OK = p → 2 ∣ ord q x) :
    2 ∣ ord p (Units.map (Algebra.norm K) x) := by
  have ha0 : a ≠ 0 := by intro he; exact x.ne_zero (by simp [ha, he])
  have hnorm : ((Units.map (Algebra.norm K) x : Kˣ) : K) =
      algebraMap OK K (Algebra.intNorm OK OE a) := by
    rw [Algebra.algebraMap_intNorm (L := E)]
    exact congrArg (Algebra.norm K) ha
  have hn0 : Algebra.intNorm OK OE a ≠ 0 := by
    intro he
    exact (Units.map (Algebra.norm K) x).ne_zero (by simp [he] at hnorm)
  rw [ord_integral p hn0 _ hnorm]
  have H := idealNorm_even p (Ideal.span {a}) (by simpa using ha0) (fun q hq ↦ by
    have he := h q hq
    rw [ord_integral q ha0 x ha] at he
    exact_mod_cast he)
  rw [Ideal.relNorm_singleton] at H
  exact_mod_cast H

/-- A number-field norm preserves even order at a prime if every order upstairs over it is even. -/
theorem relativeNorm_order_even (p : HeightOneSpectrum OK) (x : Eˣ)
    (h : ∀ q : HeightOneSpectrum OE, q.under OK = p → 2 ∣ ord q x) :
    2 ∣ ord p (Units.map (Algebra.norm K) x) := by
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective OE (x : E)
  have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := E) hb
  let B := Units.mk0 (algebraMap OE E b) hb0
  have he : ((x*B^2 : Eˣ) : E) = algebraMap OE E (a*b) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ← hab, map_mul]
    change _ / _ * (algebraMap OE E b)^2 = _
    field_simp
  have H := norm_integral_even p (x*B^2) he (fun q hq ↦ by
    rw [ord_mul, ord_pow]
    exact dvd_add (h q hq) (by simp))
  rw [map_mul, map_pow, ord_mul, ord_pow] at H
  omega

end Proofs.Beal.ElevenQuadraticSupport
