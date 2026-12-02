module

public import Proofs.Beal.ElevenArchiveFamily
public import Proofs.Beal.ElevenPrimeEleven

/-! # Finite coverage of every prime ideal over a rational prime below a norm bound -/

@[expose] public section

namespace Proofs.Beal.ElevenBoundedPrimeFamily

open NumberField IsDedekindDomain ElevenArchiveFamily ElevenResidueCertificate
open scoped NumberField

local notation "O" => 𝓞 ElevenSelmerField

/-- The finite residue-degree checks suffice for every prime ideal under the stated norm bound. -/
theorem prime_principal_of_checks (p B E : ℕ) [hp : Fact p.Prime]
    (families : ℕ → List Witness) (certs : ℕ → Certificate) (hcut : B < p^(E+1))
    (ok : ∀ e : ℕ, 1 ≤ e → e ≤ E → checkGroup p (p^e) (families e) (certs e) = true)
    (P : Ideal O) (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (hB : P.absNorm ≤ B) :
    Submodule.IsPrincipal P := by
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hpP : (p : O) ∈ P := by
    have hm := (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
    simpa using hm
  have hne : P ≠ ⊥ := by
    intro hbot
    have hz : (p : O) = 0 := (show (p : O) ∈ (⊥ : Ideal O) from hbot ▸ hpP)
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp hz)
  let e := P.inertiaDeg ℤ
  have hq : P.absNorm = p^e := (Ideal.pow_inertiaDeg p P).symm
  have hpos : 1 ≤ e := by
    by_contra! hn
    have : e = 0 := by omega
    rw [this,pow_zero] at hq
    exact hP.1.ne_top (Ideal.absNorm_eq_one_iff.mp hq)
  have hle : e ≤ E := by
    by_contra! hn
    have hge := Nat.pow_le_pow_right hp.out.pos (show E+1 ≤ e by omega)
    omega
  exact checkGroup_principal (ok e hpos hle) (⟨P,hP.1,hne⟩ : HeightOneSpectrum O) hpP hq

/-- Principality checks indexed by rational primes cover all bounded prime ideals. -/
theorem principal_of_prime_families {B : ℕ}
    (checks : ∀ p : ℕ, p.Prime → p ≤ B → ∀ P : Ideal O,
      P ∈ (Ideal.span {(p : ℤ)}).primesOver O → P.absNorm ≤ B → Submodule.IsPrincipal P)
    (v : HeightOneSpectrum O) (h : v.asIdeal.absNorm ≤ B) : Submodule.IsPrincipal v.asIdeal := by
  let p := (v.asIdeal.under ℤ).absNorm
  let : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have hv : 0 < v.asIdeal.absNorm :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero v.ne_bot)
  have hp : p ≤ v.asIdeal.absNorm := Nat.le_of_dvd hv (Int.absNorm_under_dvd_absNorm _)
  exact checks p (Nat.absNorm_under_prime _) (hp.trans h) v.asIdeal
    ⟨v.isPrime, Int.liesOver_span_absNorm _⟩ h

end Proofs.Beal.ElevenBoundedPrimeFamily

namespace Proofs.Beal

open NumberField Ideal

local notation "OK" => 𝓞 ElevenRealField
local notation "OL" => 𝓞 ElevenSelmerField
local notation "p₁₁" => (Ideal.span {(11 : ℤ)})

/-- All five primes above eleven have absolute norm eleven. -/
theorem elevenSelmer_absNorm_of_mem_primesOver_eleven (P : Ideal OL)
    (hP : P ∈ Ideal.primesOver p₁₁ OL) : P.absNorm = 11 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : (p₁₁).IsMaximal := Int.ideal_span_isMaximal_of_prime 11
  obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp elevenReal_ncard_primesOver_eleven
  have hQmem : Q ∈ Ideal.primesOver p₁₁ OK := hQ ▸ Set.mem_singleton Q
  let : Q.IsPrime := hQmem.1
  let : Q.LiesOver p₁₁ := hQmem.2
  have hsets : Ideal.primesOver p₁₁ OL = Q.primesOver OL := by
    ext J
    constructor
    · rintro ⟨hp, ho⟩
      have hm : J.under OK ∈ Ideal.primesOver p₁₁ OK := ⟨inferInstance, inferInstance⟩
      rw [hQ, Set.mem_singleton_iff] at hm
      exact ⟨hp, ⟨hm.symm⟩⟩
    · rintro ⟨hp, ho⟩
      exact ⟨hp, Ideal.LiesOver.trans J Q p₁₁⟩
  let : IsPrincipalIdealRing OK := classNumber_eq_one_iff.mp elevenRealField_classNumber
  let : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p₁₁
  have hsum := Ideal.sum_ramification_inertia_eq_finrank Q OL
  have hdeg := Module.finrank_mul_finrank ℤ OK OL
  rw [RingOfIntegers.rank, RingOfIntegers.rank, elevenRealField_finrank,
    elevenSelmerField_finrank] at hdeg
  have hr : Module.finrank OK OL = 5 := by omega
  have hcard : Fintype.card (Q.primesOver OL) = 5 := by
    have h := elevenSelmer_ncard_primesOver_eleven
    rw [hsets] at h
    change Nat.card (Q.primesOver OL) = 5 at h
    rwa [Nat.card_eq_fintype_card] at h
  let weight (v : Q.primesOver OL) := v.1.ramificationIdx OK * v.1.inertiaDeg OK
  have pos (v : Q.primesOver OL) : 1 ≤ weight v :=
    Nat.mul_pos (v.1.ramificationIdx_pos OK) (v.1.inertiaDeg_pos OK)
  have hsum' : ∑ v : Q.primesOver OL, weight v = 5 := hsum.trans hr
  have heq (v : Q.primesOver OL) : weight v = 1 := by
    by_contra hn
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : Q.primesOver OL => 1)
      (g := weight) (fun t _ => pos t)
      ⟨v, Finset.mem_univ _, lt_of_le_of_ne (pos v) (Ne.symm hn)⟩
    simp [hsum', hcard] at hlt
  have same (J : Q.primesOver OL) : J.1.absNorm = Q.absNorm := by
    let : J.val.IsPrime := J.prop.1
    let : J.val.LiesOver Q := J.prop.2
    have hi : J.1.inertiaDeg OK = 1 := Nat.eq_one_of_dvd_one (heq J ▸ dvd_mul_left ..)
    rw [← Ideal.absNorm_pow_inertiaDeg Q J.val, hi, pow_one]
  have h0 := ElevenClassWitness.prime_over_witness11
  rw [hsets] at hP h0
  exact (same ⟨P, hP⟩).trans ((same ⟨_, h0⟩).symm.trans ElevenClassWitness.absNorm_witness11)

end Proofs.Beal
