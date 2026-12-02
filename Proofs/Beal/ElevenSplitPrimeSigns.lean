module

public import Proofs.Beal.ElevenWeilInterface
public import Proofs.Beal.ElevenClassNumber

/-! # Sign characters on a split group of five primes

A sign character of the ordinary ideal class group has product one on the
prime factors of a principal ideal. For five factors with a common
nonnegative weight, this improves the lower bound from −5 to −3.
-/

@[expose] public section

namespace Proofs.Beal.ElevenSplitPrimeSigns

open NumberField IsDedekindDomain ElevenClassCharacterTest ElevenWeilInterface
open scoped NumberField nonZeroDivisors

variable {L : Type*} [Field L] [NumberField L]

/-- The signs of prime ideals with principal product multiply to one. -/
theorem product_signs_of_principal {ι : Type*} [Fintype ι]
    (χ : ClassGroup (𝓞 L) →* ℤˣ) (v : ι → HeightOneSpectrum (𝓞 L))
    (h : Submodule.IsPrincipal (∏ i, (v i).asIdeal)) :
    ∏ i, χ (primeClass (v i)) = 1 := by
  let I (i : ι) : (Ideal (𝓞 L))⁰ :=
    ⟨(v i).asIdeal, mem_nonZeroDivisors_of_ne_zero (v i).ne_bot⟩
  have hc : ClassGroup.mk0 (∏ i, I i) = 1 := by
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    change Submodule.IsPrincipal ((nonZeroDivisors (Ideal (𝓞 L))).subtype (∏ i, I i))
    rw [map_prod]
    exact h
  calc
    _ = χ (ClassGroup.mk0 (∏ i, I i)) := by simp only [map_prod]; rfl
    _ = 1 := by rw [hc, map_one]

/-- Five signs of product one have at least one positive sign. -/
theorem three_neg_le_sum (s : Fin 5 → ℤˣ) (h : ∏ i, s i = 1) :
    (-3 : ℝ) ≤ ∑ i, signVal (s i) := by
  have hone : ∃ i, s i = 1 := by
    by_contra! hn
    have hneg (i) : s i = -1 := (Int.units_eq_one_or _).resolve_left (hn i)
    have hbad : (-1 : ℤˣ)^5 = 1 := by simpa only [hneg, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using h
    exact (by decide : (-1 : ℤˣ)^5 ≠ 1) hbad
  obtain ⟨j, hj⟩ := hone
  have lb (i : Fin 5) : (if i = j then (2 : ℝ) else 0) - 1 ≤ signVal (s i) := by
    by_cases hij : i = j
    · norm_num [hij, hj]
    · rcases signVal_eq_one_or (s i) with hi | hi <;> simp [hij, hi]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lb i)
  norm_num [Finset.sum_sub_distrib] at ht
  exact ht

local notation "OK" => 𝓞 ElevenRealField
local notation "OL" => 𝓞 ElevenSelmerField

/-- Every real-subfield ideal is principal; its extended ideal has trivial sign. -/
theorem product_signs_of_extended_ideal (χ : ClassGroup OL →* ℤˣ)
    (v : Fin 5 → HeightOneSpectrum OL) (Q : Ideal OK)
    (hprod : ∏ i, (v i).asIdeal = Q.map (algebraMap OK OL)) :
    ∏ i, χ (primeClass (v i)) = 1 := by
  let : IsPrincipalIdealRing OK := classNumber_eq_one_iff.mp elevenRealField_classNumber
  apply product_signs_of_principal
  rw [hprod]
  exact Submodule.IsPrincipal.map_ringHom (algebraMap OK OL) inferInstance

/-- First-power contribution of an equal-norm block in the signed prime sum. -/
theorem first_power_lower_bound (χ : ClassGroup OL →* ℤˣ)
    (v : Fin 5 → HeightOneSpectrum OL) (Q : Ideal OK)
    (hprod : ∏ i, (v i).asIdeal = Q.map (algebraMap OK OL))
    (q : ℕ) (hn : ∀ i, primeNorm (v i) = q) (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w q 1) :
    -3 * w q 1 ≤ ∑ i, w (primeNorm (v i)) 1 * signVal (χ (primeClass (v i)) ^ 1) := by
  have h := three_neg_le_sum (fun i => χ (primeClass (v i)))
    (product_signs_of_extended_ideal χ v Q hprod)
  simpa only [hn, pow_one, ← Finset.mul_sum, mul_comm (w q 1) (-3)] using
    (mul_le_mul_of_nonneg_left h hw)

variable (L) in
/-- A numerical gap tested on actual class characters which are trivial through Y. -/
def CharacterGap (X : ℕ) (w : ℕ → ℕ → ℝ) (A : ℝ) (Y : ℕ) : Prop :=
  ∀ χ : ClassGroup (𝓞 L) →* ℤˣ, χ ≠ 1 →
    (∀ v, primeNorm v ≤ Y → χ (primeClass v) = 1) →
    Real.log |(discr L : ℝ)| < A + signedSum L X w (fun v => χ (primeClass v))

theorem detectsSigns_of_characterGap {X Y : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ}
    (weil : WeilInequality L X w A) (gap : CharacterGap L X w A Y) : DetectsSigns L Y := by
  intro χ hχ
  by_contra h
  have ht : ∀ v : HeightOneSpectrum (𝓞 L), primeNorm v ≤ Y → χ (primeClass v) = 1 := by
    intro v hv
    by_contra hn
    exact h ⟨v, hv, hn⟩
  exact (gap χ hχ ht).not_ge (weil χ hχ)

end Proofs.Beal.ElevenSplitPrimeSigns
