module

public import Proofs.Beal.ElevenSplitPrimeSigns
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.RamificationInertia.Basic

/-! # A complete fiber of primes in the relative quintic extension

An injection of as many primes as the extension degree exhausts the fiber.
Every factor then has ramification index and residue degree one.
-/

@[expose] public section

namespace Proofs.Beal.ElevenSplitPrimeProduct

open NumberField IsDedekindDomain ElevenClassCharacterTest ElevenWeilInterface

/-- A full set of distinct primes over a nonzero maximal ideal gives its extended
ideal as their product, with ramification index and inertia degree one at each prime. -/
theorem product_of_full_fiber {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    [Module.Flat R S] [Module.IsTorsionFree R S] {ι : Type*} [Fintype ι]
    (Q : Ideal R) [Q.IsMaximal] (hQ : Q ≠ ⊥)
    (v : ι → HeightOneSpectrum S) (hv : Function.Injective v)
    (ho : ∀ i, (v i).asIdeal.LiesOver Q) (hr : Module.finrank R S = Fintype.card ι) :
    (∏ i, (v i).asIdeal) = Q.map (algebraMap R S) ∧
      ∀ i, (v i).asIdeal.ramificationIdx R = 1 ∧ (v i).asIdeal.inertiaDeg R = 1 := by
  classical
  let j (i : ι) : Q.primesOver S := ⟨(v i).asIdeal, (v i).isPrime, ho i⟩
  have hj : Function.Injective j := fun i k h => hv <| HeightOneSpectrum.ext (congrArg Subtype.val h)
  let weight (P : Q.primesOver S) := P.1.ramificationIdx R * P.1.inertiaDeg R
  have pos (P : Q.primesOver S) : 1 ≤ weight P :=
    Nat.mul_pos (P.1.ramificationIdx_pos R) (P.1.inertiaDeg_pos R)
  have hsum : ∑ P, weight P = Fintype.card ι :=
    (Ideal.sum_ramification_inertia_eq_finrank Q S).trans hr
  have hcard : Fintype.card (Q.primesOver S) = Fintype.card ι := by
    refine le_antisymm ?_ (Fintype.card_le_of_injective j hj)
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum] using
      Finset.sum_le_sum (s := Finset.univ) (fun P _ => pos P)
  have hweight (P : Q.primesOver S) : weight P = 1 := by
    by_contra hn
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun T _ => pos T)
      ⟨P, Finset.mem_univ _, lt_of_le_of_ne (pos P) (Ne.symm hn)⟩
    simp [hcard, hsum] at hlt
  have ef (P : Q.primesOver S) : P.1.ramificationIdx R = 1 ∧ P.1.inertiaDeg R = 1 :=
    ⟨Nat.eq_one_of_dvd_one (hweight P ▸ dvd_mul_right ..),
      Nat.eq_one_of_dvd_one (hweight P ▸ dvd_mul_left ..)⟩
  let e := Equiv.ofBijective j (hj.bijective_of_nat_card_le (by
    simpa only [Nat.card_eq_fintype_card] using hcard.le))
  refine ⟨?_, fun i => ef (j i)⟩
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hQ, ← Finset.prod_set_coe]
  exact Fintype.prod_equiv e _ _ fun i => by
    change (v i).asIdeal = (j i).1 ^ (j i).1.ramificationIdx R
    rw [(ef (j i)).1, pow_one]

local notation "OK" => 𝓞 ElevenRealField
local notation "OL" => 𝓞 ElevenSelmerField

/-- Five distinct primes above the same real-subfield prime give its entire factorization.
Their absolute norms all equal the absolute norm of the base prime. -/
theorem five_prime_product (Q : HeightOneSpectrum OK) (v : Fin 5 → HeightOneSpectrum OL)
    (hv : Function.Injective v) (ho : ∀ i, (v i).asIdeal.LiesOver Q.asIdeal) :
    (∏ i, (v i).asIdeal) = Q.asIdeal.map (algebraMap OK OL) ∧
      ∀ i, primeNorm (v i) = Q.asIdeal.absNorm := by
  let : IsPrincipalIdealRing OK := classNumber_eq_one_iff.mp elevenRealField_classNumber
  have hdeg := Module.finrank_mul_finrank ℤ OK OL
  rw [RingOfIntegers.rank, RingOfIntegers.rank, elevenRealField_finrank,
    elevenSelmerField_finrank] at hdeg
  obtain ⟨hp, hef⟩ := product_of_full_fiber Q.asIdeal Q.ne_bot v hv ho (by
    rw [Fintype.card_fin]
    omega)
  refine ⟨hp, fun i => ?_⟩
  let := ho i
  exact (by simpa only [(hef i).2, pow_one] using
    (Ideal.absNorm_pow_inertiaDeg Q.asIdeal (v i).asIdeal).symm)

/-- The signed first-power sum is bounded below by minus three common weights. -/
theorem first_power_lower_bound (χ : ClassGroup OL →* ℤˣ) (Q : HeightOneSpectrum OK)
    (v : Fin 5 → HeightOneSpectrum OL) (hv : Function.Injective v)
    (ho : ∀ i, (v i).asIdeal.LiesOver Q.asIdeal)
    (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w Q.asIdeal.absNorm 1) :
    -3 * w Q.asIdeal.absNorm 1 ≤ ∑ i, w (primeNorm (v i)) 1 * signVal (χ (primeClass (v i)) ^ 1) := by
  obtain ⟨hp, hn⟩ := five_prime_product Q v hv ho
  exact ElevenSplitPrimeSigns.first_power_lower_bound χ v Q.asIdeal hp _ hn w hw

end Proofs.Beal.ElevenSplitPrimeProduct
