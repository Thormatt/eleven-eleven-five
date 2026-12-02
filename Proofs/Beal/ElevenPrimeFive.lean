module

public import Proofs.Beal.ElevenDyadicPrime
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Int

/-! # Ramification at 5 in the degree-25 Selmer field

A lift of the residue fifth root makes the constant term in the translated
binomial exactly 5 times a local unit. The resulting ideal containment
bounds ramification without a choice of uniformizer.
-/

@[expose] public section

namespace Proofs.Beal

private def fiveRootLift {R : Type*} [CommRing R] (t : R) : R :=
  -2*t^4 - 2*t^3 - 2*t^2 + t - 1

private def fiveQuotient {R : Type*} [CommRing R] (t : R) : R :=
  431424*t^4 + 661452*t^3 - 155387*t^2 - 450516*t - 103220

private def fiveBezout {R : Type*} [CommRing R] (t : R) : R :=
  304860*t^4 + 710933*t^3 + 75519*t^2 - 549808*t - 148217

private theorem fiveRootLift_spec {R : Type*} [CommRing R] {t : R}
    (ht : elevenTracePolynomial t = 0) :
    elevenRadicand t - (fiveRootLift t)^5 = 5 * fiveQuotient t ∧
      fiveQuotient t * (t+3) = 1 + 5 * fiveBezout t := by
  unfold elevenTracePolynomial at ht
  simp only [elevenRadicand, fiveRootLift, fiveQuotient, fiveBezout]
  constructor
  · linear_combination (32*t^15+128*t^14+480*t^13+1008*t^12+2400*t^11+
      3808*t^10+8288*t^9+11440*t^8+25728*t^7+31512*t^6+77440*t^5+
      83264*t^4+232658*t^3+212424*t^2+704278*t+516099)*ht
  · linear_combination 431424*ht

/-- In any Dedekind ring realizing the two integral generators, each prime
over 5 contains 5 in its fifth ideal power. -/
theorem five_mem_fifth_power_of_eleven_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [hP : P.IsPrime] {t b : R} (ht : elevenTracePolynomial t = 0)
    (hb : b^5 = elevenRadicand t) (h5 : (5 : R) ∈ P) : (5 : R) ∈ P^5 := by
  let w := fiveRootLift t
  let z := b - w
  let k := fiveQuotient t
  let c := k-z*(w^4+2*w^3*z+2*w^2*z^2+w*z^3)
  obtain ⟨hw, hk⟩ := fiveRootLift_spec ht
  have hz : z^5 = c*5 := by
    dsimp only [c,z,k,w]
    linear_combination hb + hw
  have hzP : z ∈ P := hP.mem_of_pow_mem 5 (hz ▸ P.mul_mem_left c h5)
  have hkP : k ∉ P := by
    intro hm
    have hprod : fiveQuotient t * (t+3) ∈ P := P.mul_mem_right _ hm
    rw [hk] at hprod
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr ((P.add_mem_iff_left (P.mul_mem_right _ h5)).mp hprod))
  have hc : c ∉ P := by
    intro hcP
    apply hkP
    simpa only [c, sub_add_cancel] using P.add_mem hcP (P.mul_mem_right _ hzP :
      z*(w^4+2*w^3*z+2*w^2*z^2+w*z^3) ∈ P)
  exact (Ideal.IsPrime.mul_mem_pow P (hz ▸ Ideal.pow_mem_pow hzP 5)).resolve_left hc

open NumberField Polynomial ElevenUnits

private theorem eleven_dvd_residue_card {k : Type*} [Field k] [Fintype k] [CharP k 5]
    {t : k} (ht : elevenTracePolynomial t = 0) : 11 ∣ Fintype.card k - 1 := by
  let ι := ZMod.castHom (by decide : 5 ∣ 25) k
  let φ : ResidueRing →+* k := AdjoinRoot.lift ι t (by
    simpa only [residuePolynomial, elevenTracePolynomial, eval₂_add, eval₂_sub,
      eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat, eval₂_one] using ht)
  let z := φ residueZeta
  have hz : z^11 = 1 := by rw [← map_one φ, ← residueZeta_pow_eleven, map_pow]
  have hne : z ≠ 1 := by
    have hu := residueZeta_sub_one_isUnit.map φ
    rw [map_sub, map_one] at hu
    intro h
    exact hu.ne_zero (sub_eq_zero.mpr h)
  have ho : orderOf z = 11 := ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp
    (orderOf_dvd_of_pow_eq_one hz)).resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))
  have hz0 : z ≠ 0 := by rintro h; simp [h] at hz
  exact ho ▸ orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one z hz0)

private theorem span_five_norm :
    (Ideal.span {(5 : 𝓞 ElevenSelmerField)}).absNorm = 5^25 := by
  change (Ideal.span {((5 : ℕ) : 𝓞 ElevenSelmerField)}).absNorm = 5^25
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, elevenSelmerField_finrank]

/-- The residue degree at a prime above 5 is at least five. -/
theorem eleven_prime_five_norm_lower (P : Ideal (𝓞 ElevenSelmerField)) [P.IsMaximal]
    {t : 𝓞 ElevenSelmerField} (ht : elevenTracePolynomial t = 0) (h5 : (5 : 𝓞 ElevenSelmerField) ∈ P) :
    5^5 ≤ P.absNorm := by
  let k := (𝓞 ElevenSelmerField) ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  let q := Ideal.Quotient.mk P
  have hq : (5 : k) = 0 := by
    rw [← map_ofNat q 5]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h5
  let _ : CharP k 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr hq
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr h5)
  rw [span_five_norm] at hd
  obtain ⟨n, hn, he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  have hnz : Nat.card k ≠ 0 := by
    rw [← Ideal.absNorm_eq_natCard, he]
    positivity
  let _ : Finite k := Nat.finite_of_card_ne_zero hnz
  let _ : Fintype k := Fintype.ofFinite k
  have htrace : elevenTracePolynomial (q t) = 0 := by
    simpa only [elevenTracePolynomial, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_one, map_zero] using congrArg q ht
  have h11 := eleven_dvd_residue_card htrace
  have hcard : Fintype.card k = 5^n := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, he]
  have hgt := Fintype.one_lt_card (α := k)
  rw [hcard] at h11 hgt
  have hn5 : 5 ≤ n := by
    by_contra! h
    interval_cases n <;> first | (norm_num at h11; done) | norm_num at hgt
  rw [he]
  exact Nat.pow_le_pow_right (by decide) hn5

/-- The ideal (5) is exactly the fifth power of each prime above it. -/
theorem eleven_prime_five_fifth (P : Ideal (𝓞 ElevenSelmerField)) [P.IsMaximal]
    {t b : 𝓞 ElevenSelmerField} (ht : elevenTracePolynomial t = 0) (hb : b^5 = elevenRadicand t)
    (h5 : (5 : 𝓞 ElevenSelmerField) ∈ P) : Ideal.span {(5 : 𝓞 ElevenSelmerField)} = P^5 := by
  have hle := (Ideal.span_singleton_le_iff_mem (P^5)).mpr (five_mem_fifth_power_of_eleven_prime P ht hb h5)
  have hn := eleven_prime_five_norm_lower P ht h5
  have hge : 5^25 ≤ (P^5).absNorm := by
    rw [map_pow]
    exact Nat.pow_le_pow_left hn 5
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have heq := span_five_norm
  rw [hI, map_mul] at heq
  have hone : I.absNorm = 1 := by
    have hp : 0 < (P^5).absNorm := lt_of_lt_of_le (by decide : 0 < 5^25) hge
    by_contra! h
    rcases Nat.eq_zero_or_pos I.absNorm with hz | hi
    · rw [hz, mul_zero] at heq
      norm_num at heq
    · have hlt := Nat.mul_lt_mul_of_pos_left (by omega : 1 < I.absNorm) hp
      rw [Nat.mul_one] at hlt
      omega
  simpa only [Ideal.absNorm_eq_one_iff.mp hone, Ideal.mul_top] using hI

private theorem five_mem_of_lies (P : Ideal (𝓞 ElevenSelmerField))
    (hp : P ∈ (Ideal.span {(5 : ℤ)}).primesOver (𝓞 ElevenSelmerField)) :
    (5 : 𝓞 ElevenSelmerField) ∈ P := by
  have : P.LiesOver (Ideal.span {(5 : ℤ)}) := hp.2
  have h := (Ideal.mem_of_liesOver (P := P) (p := Ideal.span {(5 : ℤ)}) (5 : ℤ)).mp
    (Ideal.mem_span_singleton_self (5 : ℤ))
  simpa only [map_ofNat] using h

/-- There is at most one prime above five in the actual degree-25 field. -/
theorem eleven_primesOver_five_card :
    ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 ElevenSelmerField)).ncard ≤ 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : (Ideal.span {(5 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 5
  apply (Set.ncard_le_one (IsDedekindDomain.primesOver_finite _ _)).mpr
  intro P hP Q hQ
  have h5P := five_mem_of_lies P hP
  have h5Q := five_mem_of_lies Q hQ
  have HP := hP.1
  have HQ := hQ.1
  have hmax : P.IsMaximal := HP.isMaximal (fun h => (by norm_num : (5 : 𝓞 ElevenSelmerField) ≠ 0)
    (show (5 : 𝓞 ElevenSelmerField) ∈ (⊥ : Ideal _) from h ▸ h5P))
  let ι := algebraMap (𝓞 ElevenRealField) (𝓞 ElevenSelmerField)
  have ht : elevenTracePolynomial (ι elevenRealTrace) = 0 := by
    simpa only [elevenTracePolynomial, map_add, map_sub, map_mul, map_ofNat, map_pow,
      map_one, map_zero] using congrArg ι elevenRealTrace_eq_zero
  have hb : elevenSelmerIntegral^5 = elevenRadicand (ι elevenRealTrace) := by
    rw [elevenSelmerIntegral_pow]
    simp only [ι, elevenRadicand, map_sub, map_add, map_mul, map_ofNat, map_neg, map_pow]
  have hle : P^5 ≤ Q := by
    rw [← eleven_prime_five_fifth P ht hb h5P]
    exact (Ideal.span_singleton_le_iff_mem Q).mpr h5Q
  exact hmax.eq_of_le HQ.ne_top (Ideal.IsPrime.le_of_pow_le hle)

/-- The lower bound follows from lying-over and the upper bound from ramification. -/
theorem eleven_primesOver_five_ncard :
    ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 ElevenSelmerField)).ncard = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : (Ideal.span {(5 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 5
  exact le_antisymm eleven_primesOver_five_card (IsDedekindDomain.one_le_primesOver_ncard _ _)

end Proofs.Beal
