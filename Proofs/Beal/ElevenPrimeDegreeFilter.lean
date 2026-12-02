module

public import Proofs.Beal.ElevenPrimeEleven

/-! # Residue degrees away from eleven in the Selmer field -/

@[expose] public section

namespace Proofs.Beal

open NumberField Ideal

local notation "OK" => 𝓞 ElevenRealField
local notation "OL" => 𝓞 ElevenSelmerField
local notation "OM" => 𝓞 ElevenCyclotomic

/-- The cyclotomic residue degree divides twice the degree at any Selmer-field prime
above an unramified rational prime for the eleventh cyclotomic field. -/
theorem elevenSelmer_orderOf_dvd_twice_inertiaDeg (p : ℕ) [Fact p.Prime] (P : Ideal OL)
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver OL) (h11 : ¬ p ∣ 11) :
    orderOf (p : ZMod 11) ∣ 2 * P.inertiaDeg ℤ := by
  classical
  let pZ := Ideal.span {(p : ℤ)}
  let : pZ.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : P.IsPrime := hP.1
  let : P.LiesOver pZ := hP.2
  let Q := P.under OK
  let : Q.IsPrime := inferInstanceAs (P.under OK).IsPrime
  let : P.LiesOver Q := inferInstanceAs (P.LiesOver (P.under OK))
  let : Q.LiesOver pZ := inferInstanceAs ((P.under OK).LiesOver pZ)
  let : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q pZ
  obtain ⟨⟨U, hU, hUQ⟩⟩ := Q.nonempty_primesOver (S := OM)
  let : U.LiesOver pZ := Ideal.LiesOver.trans U Q pZ
  have hcyc : U.inertiaDeg ℤ = orderOf (p : ZMod 11) :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p ElevenCyclotomic U h11
  let : IsPrincipalIdealRing OK := classNumber_eq_one_iff.mp elevenRealField_classNumber
  have hsum := Ideal.sum_ramification_inertia_eq_finrank Q OM
  have hdeg := Module.finrank_mul_finrank ℤ OK OM
  rw [RingOfIntegers.rank, RingOfIntegers.rank, elevenRealField_finrank,
    IsCyclotomicExtension.Rat.finrank 11 ElevenCyclotomic, Nat.totient_prime (by decide)] at hdeg
  have hdeg' : Module.finrank OK OM = 2 := by omega
  let u : Q.primesOver OM := ⟨U, hU, hUQ⟩
  have hterm : U.ramificationIdx OK * U.inertiaDeg OK ≤ Module.finrank OK OM := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun w : Q.primesOver OM =>
      w.1.ramificationIdx OK * w.1.inertiaDeg OK) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  have hle : U.inertiaDeg OK ≤ 2 := by
    rw [← hdeg']
    exact (Nat.le_mul_of_pos_left _ (U.ramificationIdx_pos OK)).trans hterm
  have hpos := U.inertiaDeg_pos OK
  have hrel : U.inertiaDeg OK ∣ 2 := by
    rcases (show U.inertiaDeg OK = 1 ∨ U.inertiaDeg OK = 2 by omega) with h | h <;> simp [h]
  rw [← hcyc, Ideal.inertiaDeg_tower (R := ℤ) Q U, mul_comm (Q.inertiaDeg ℤ)]
  exact Nat.mul_dvd_mul hrel (Ideal.inertiaDeg_below_dvd (R := ℤ) Q P)

private theorem small_power_table :
    ∀ (a : ZMod 11) (n : Fin 5), a.val ≠ 1 → a.val ≠ 10 → n.val ≠ 0 → a ^ (2 * n.val) ≠ 1 := by
  decide

/-- At rational primes larger than eleven outside the two classes ±1 modulo eleven,
every prime of the degree-25 field has residue degree at least five. -/
theorem elevenSelmer_five_le_inertiaDeg (p : ℕ) [Fact p.Prime] (P : Ideal OL)
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver OL) (hp : 11 < p)
    (h1 : p % 11 ≠ 1) (h10 : p % 11 ≠ 10) : 5 ≤ P.inertiaDeg ℤ := by
  let : P.IsPrime := hP.1
  by_contra! hsmall
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (elevenSelmer_orderOf_dvd_twice_inertiaDeg p P hP
    (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  exact small_power_table (p : ZMod 11) ⟨P.inertiaDeg ℤ, hsmall⟩
    (by simpa only [ZMod.val_natCast] using h1) (by simpa only [ZMod.val_natCast] using h10)
    (P.inertiaDeg_pos ℤ).ne' hpow

end Proofs.Beal
