module

public import Proofs.Beal.ElevenChartResidual
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # The quadratic class characters needed for the bounded-prime test

An even finite abelian group has a quotient of order two. Hence only
sign-valued ordinary ideal-class characters need to be detected in the
bounded-prime estimate for the signed residual equation.
-/

@[expose] public section

namespace Proofs.Beal.ElevenClassCharacterTest

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

/-- An even finite abelian group admits a nontrivial sign character. -/
theorem exists_sign_character {G : Type*} [CommGroup G] [Finite G] (h : 2 ∣ Nat.card G) :
    ∃ χ : G →* ℤˣ, χ ≠ 1 := by
  obtain ⟨H,hH,_⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card (G := G) h
  have hc : Nat.card (G ⧸ H) = 2 := H.index_eq_card.symm.trans hH
  have hu : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int
  let f : G ⧸ H ≃* ℤˣ := mulEquivOfPrimeCardEq hc hu
  let χ := f.toMonoidHom.comp (QuotientGroup.mk' H)
  have hsur : Function.Surjective χ := f.surjective.comp (QuotientGroup.mk'_surjective H)
  obtain ⟨x,hx⟩ := hsur (-1)
  refine ⟨χ,fun he => ?_⟩
  rw [he] at hx
  exact (by decide : (1 : ℤˣ) ≠ -1) hx

variable {L : Type*} [Field L] [NumberField L]
local notation "O" => 𝓞 L

/-- The ordinary class of a nonzero prime ideal. -/
noncomputable def primeClass (v : HeightOneSpectrum O) : ClassGroup O :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- Every nontrivial sign character takes a nontrivial value on a prime up to the cutoff. -/
def DetectsSigns (L : Type*) [Field L] [NumberField L] (bound : ℕ) : Prop :=
  ∀ χ : ClassGroup (𝓞 L) →* ℤˣ, χ ≠ 1 →
    ∃ v : HeightOneSpectrum (𝓞 L), v.asIdeal.absNorm ≤ bound ∧ χ (primeClass v) ≠ 1

/-- A bounded-prime test for oddness only needs the small prime classes to be squares. -/
theorem classNumber_odd_of_detection {bound : ℕ} (det : DetectsSigns L bound)
    (small : ∀ v : HeightOneSpectrum O, v.asIdeal.absNorm ≤ bound → IsSquare (primeClass v)) :
    Odd (classNumber L) := by
  by_contra hn
  have hd : 2 ∣ Nat.card (ClassGroup O) := by
    rw [Nat.card_eq_fintype_card, ← classNumber]
    exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
  obtain ⟨χ,hχ⟩ := exists_sign_character hd
  obtain ⟨v,hv,hnv⟩ := det χ hχ
  obtain ⟨x,hx⟩ := (small v hv).exists_sq
  exact hnv (by rw [hx,map_pow,Int.units_sq])

theorem classNumber_odd_of_principal {bound : ℕ} (det : DetectsSigns L bound)
    (small : ∀ v : HeightOneSpectrum O, v.asIdeal.absNorm ≤ bound → Submodule.IsPrincipal v.asIdeal) :
    Odd (classNumber L) := by
  apply classNumber_odd_of_detection det
  intro v hv
  have ho : primeClass v = 1 := by
    rw [primeClass,ClassGroup.mk0_eq_one_iff]
    exact small v hv
  rw [ho]
  exact ⟨1, by simp⟩

/-- The two inputs are the analytic sign-character bound and the finite principal-ideal checks. -/
theorem eleven_residual_of_bounded_primes
    (det : DetectsSigns ElevenSelmerField 70000)
    (small : ∀ v : HeightOneSpectrum (𝓞 ElevenSelmerField), v.asIdeal.absNorm ≤ 70000 →
      Submodule.IsPrincipal v.asIdeal)
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  ElevenChartResidual.eleven_residual_of_odd (classNumber_odd_of_principal det small) a b c h h10

end Proofs.Beal.ElevenClassCharacterTest
