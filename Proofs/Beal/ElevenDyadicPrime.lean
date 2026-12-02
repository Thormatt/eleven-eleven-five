module

public import Proofs.Beal.ElevenSelmerField
public import Proofs.Beal.ElevenGoodReduction
public import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.LinearCombination

/-! # The prime above two in the degree-25 descent field

The fifth power of the integral generator is twice a unit. The principal
ideal it generates has norm 32. At a maximal ideal containing it, the
residue field contains the order-32 residue field of the real quintic field.
-/

@[expose] public section

namespace Proofs.Beal

open NumberField Ideal

noncomputable def elevenSelmerIntegral : 𝓞 ElevenSelmerField :=
  ⟨elevenSelmerGenerator, by
    apply IsIntegral.of_pow (by decide : 0 < 5)
    rw [elevenSelmerGenerator_pow]
    exact isIntegral_algebraMap_iff.mpr (elevenRadicand elevenRealTrace).property⟩

@[simp] theorem coe_elevenSelmerIntegral :
    (elevenSelmerIntegral : ElevenSelmerField) = elevenSelmerGenerator := rfl

theorem elevenSelmerIntegral_pow : elevenSelmerIntegral^5 =
    algebraMap (𝓞 ElevenRealField) (𝓞 ElevenSelmerField) (elevenRadicand elevenRealTrace) := by
  apply Subtype.ext
  exact elevenSelmerGenerator_pow

noncomputable abbrev elevenDyadicPrime : Ideal (𝓞 ElevenSelmerField) :=
  span {elevenSelmerIntegral}

/-- The exact ideal factorization in the degree-25 integer ring. -/
theorem elevenDyadicPrime_pow :
    elevenDyadicPrime^5 = span {(2 : 𝓞 ElevenSelmerField)} := by
  let t := elevenRealTrace
  let e := -t^4 + 3*t^2 - 1
  have he : IsUnit e := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(2+t)*e, ?_⟩
    apply mul_left_cancel₀ (show (4 : 𝓞 ElevenRealField) ≠ 0 by norm_num)
    have h := elevenRadicand_square elevenRealTrace_eq_zero
    change (2+t) * (-2*t^4+6*t^2-2)^2 = 4 at h
    dsimp only [e]
    linear_combination h
  have hd : elevenRadicand elevenRealTrace = 2*e := by
    change -2*t^4+6*t^2-2 = 2*(-t^4+3*t^2-1)
    ring
  rw [elevenDyadicPrime, span_singleton_pow, elevenSelmerIntegral_pow, hd, map_mul, map_ofNat,
    span_singleton_mul_right_unit (he.map _)]

theorem elevenDyadicPrime_norm : elevenDyadicPrime.absNorm = 32 := by
  apply Nat.pow_left_injective (by decide : 5 ≠ 0)
  change elevenDyadicPrime.absNorm^5 = 32^5
  rw [← map_pow, elevenDyadicPrime_pow]
  change (span {((2 : ℕ) : 𝓞 ElevenSelmerField)}).absNorm = 32^5
  rw [absNorm_span_natCast, RingOfIntegers.rank, elevenSelmerField_finrank]
  decide

theorem elevenSelmerIntegral_abs_norm : (Algebra.norm ℤ elevenSelmerIntegral).natAbs = 32 := by
  rw [← absNorm_span_singleton]
  exact elevenDyadicPrime_norm

theorem elevenDyadicPrime_residue_card :
    Nat.card ((𝓞 ElevenSelmerField) ⧸ elevenDyadicPrime) = 32 := by
  rw [← absNorm_eq_natCard, elevenDyadicPrime_norm]

private theorem two_mem_elevenDyadicPrime : (2 : 𝓞 ElevenSelmerField) ∈ elevenDyadicPrime := by
  apply (Ideal.pow_le_self (I := elevenDyadicPrime) (by decide : 5 ≠ 0))
  rw [elevenDyadicPrime_pow]
  exact subset_span (by simp)

theorem elevenDyadicPrime_isMaximal : elevenDyadicPrime.IsMaximal := by
  have hn := elevenDyadicPrime_norm
  have hnt : elevenDyadicPrime ≠ ⊤ := by
    intro h
    rw [h, absNorm_top] at hn
    contradiction
  obtain ⟨P, hP, hle⟩ := elevenDyadicPrime.exists_le_maximal hnt
  let k := (𝓞 ElevenSelmerField) ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  have hdvd := absNorm_dvd_absNorm_of_le hle
  rw [hn] at hdvd
  have hcard : Nat.card k ≠ 0 := by
    rw [← absNorm_eq_natCard]
    intro h
    simp [h] at hdvd
  let _ : Finite k := Nat.finite_of_card_ne_zero hcard
  let f : (𝓞 ElevenRealField) →+* k :=
    (Ideal.Quotient.mk P).comp (algebraMap (𝓞 ElevenRealField) (𝓞 ElevenSelmerField))
  have hker : ElevenGoodReduction.dyadicIdeal ≤ RingHom.ker f := by
    rw [span_singleton_le_iff_mem]
    change f 2 = 0
    simp only [f, map_ofNat]
    rw [← map_ofNat (Ideal.Quotient.mk P) 2, Ideal.Quotient.eq_zero_iff_mem]
    exact hle two_mem_elevenDyadicPrime
  let embedding : ElevenGoodReduction.ResidueField →+* k :=
    Ideal.Quotient.lift ElevenGoodReduction.dyadicIdeal f (fun _ ha ↦ hker ha)
  have hlo := Nat.card_le_card_of_injective embedding embedding.injective
  rw [ElevenGoodReduction.residueField_card] at hlo
  change 32 ≤ Nat.card ((𝓞 ElevenSelmerField) ⧸ P) at hlo
  rw [← absNorm_eq_natCard] at hlo
  have h32 := le_antisymm (Nat.le_of_dvd (by decide : 0 < 32) hdvd) hlo
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  rw [hI, map_mul, h32] at hn
  have hI1 : I.absNorm = 1 := by omega
  rw [absNorm_eq_one_iff.mp hI1, Ideal.mul_top] at hI
  exact hI ▸ hP

/-- The complete set of prime ideals above the rational prime two. -/
theorem eleven_primesOver_two :
    (span {(2 : ℤ)}).primesOver (𝓞 ElevenSelmerField) = {elevenDyadicPrime} := by
  have hM := elevenDyadicPrime_isMaximal
  have : elevenDyadicPrime.IsPrime := hM.isPrime
  ext P
  constructor
  · intro hP
    have hp : P.IsPrime := hP.1
    have : P.LiesOver (span {(2 : ℤ)}) := hP.2
    have h2 : (2 : 𝓞 ElevenSelmerField) ∈ P := by
      have h := (Ideal.mem_of_liesOver (P := P) (p := span {(2 : ℤ)}) (2 : ℤ))
      exact (by simpa using h.mp (subset_span (by simp)))
    have hle : elevenDyadicPrime^5 ≤ P := by
      rw [elevenDyadicPrime_pow, span_singleton_le_iff_mem]
      exact h2
    exact (hM.eq_of_le hp.ne_top (Ideal.IsPrime.le_of_pow_le hle)).symm
  · rintro rfl
    refine ⟨hM.isPrime, ⟨?_⟩⟩
    apply (Int.ideal_span_isMaximal_of_prime 2).eq_of_le
    · exact Ideal.comap_ne_top _ hM.ne_top
    · rw [span_singleton_le_iff_mem]
      exact (show (2 : 𝓞 ElevenSelmerField) ∈ elevenDyadicPrime from two_mem_elevenDyadicPrime)

theorem eleven_primesOver_two_ncard :
    ((span {(2 : ℤ)}).primesOver (𝓞 ElevenSelmerField)).ncard = 1 := by
  rw [eleven_primesOver_two, Set.ncard_singleton]

end Proofs.Beal
