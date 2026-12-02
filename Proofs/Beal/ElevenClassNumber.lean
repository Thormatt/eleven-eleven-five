module

public import Proofs.Beal.ElevenTraceField
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Minkowski's bound for the quintic trace field

A residue field of order 2, 3, or 4 cannot contain a root of the trace
polynomial. This excludes every nonzero prime ideal below the Minkowski bound.
-/

@[expose] public section

namespace Proofs.Beal

/-- Bézout identities for P and X^q-X exclude all field orders q below five. -/
theorem five_le_card_of_elevenTrace_root {k : Type*} [Field k] [Fintype k] (t : k)
    (ht : elevenTracePolynomial t = 0) : 5 ≤ Fintype.card k := by
  by_contra! h
  have hl : 1 < Fintype.card k := Fintype.one_lt_card
  have hf := FiniteField.pow_card t
  have hc := FiniteField.cast_card_eq_zero k
  have hz : t ^ Fintype.card k - t = 0 := sub_eq_zero.mpr hf
  unfold elevenTracePolynomial at ht
  apply one_ne_zero (α := k)
  interval_cases Fintype.card k
  · linear_combination (1-2*t)*ht + (2*t^4+3*t^3-6*t^2-8*t+1)*hz
  · linear_combination (1-2*t^2)*ht + (2*t^4+2*t^3-7*t^2-5*t+3)*hz
  · norm_num only [Nat.cast_ofNat] at hc
    linear_combination (2*t^2+1)*ht + (2*t^3+2*t^2-t-1)*hz +
      (-t^7-t^6+2*t^5+2*t^4-t)*hc

open NumberField Module NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors

/-- The trace relation excludes all small prime ideals; the inequality uses
only an upper bound on the field discriminant. -/
theorem eleven_classNumber_of_trace {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (t : 𝓞 K) (ht : elevenTracePolynomial t = 0)
    (hdeg : finrank ℚ K = 5) (hdisc : (discr K).natAbs ≤ 11^4) :
    classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hM
  have hI0 := nonZeroDivisors.coe_ne_zero I
  let J : Ideal (𝓞 K) := I
  have hJ : J.IsMaximal := hI.isMaximal hI0
  let k := (𝓞 K) ⧸ J
  let _ : Field k := Ideal.Quotient.field J
  have hn : Ideal.absNorm J ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  rw [Ideal.absNorm_eq_natCard] at hn
  let _ : Finite k := Nat.finite_of_card_ne_zero hn
  let _ : Fintype k := Fintype.ofFinite k
  have ht' : elevenTracePolynomial (Ideal.Quotient.mk J t) = 0 := by
    convert congrArg (Ideal.Quotient.mk J) ht using 1 <;> norm_num [elevenTracePolynomial, map_ofNat]
  have h5 := five_le_card_of_elevenTrace_root (k := k) _ ht'
  rw [← Nat.card_eq_fintype_card] at h5
  change 5 ≤ Nat.card ((𝓞 K) ⧸ J) at h5
  rw [← Ideal.absNorm_eq_natCard] at h5
  rw [nrComplexPlaces_eq_zero_iff.mpr inferInstance, hdeg] at hM
  have habs : |(discr K : ℝ)| ≤ (121 : ℝ)^2 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hdisc
  have hs := Real.sqrt_le_sqrt habs
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 121)] at hs
  change 5 ≤ Ideal.absNorm (I : Ideal (𝓞 K)) at h5
  have hreal : (5 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := by exact_mod_cast h5
  norm_num at hM
  exfalso
  linarith

/-- The real subfield of the eleventh cyclotomic field has class number one. -/
theorem elevenRealField_classNumber : classNumber ElevenRealField = 1 :=
  eleven_classNumber_of_trace elevenRealTrace elevenRealTrace_eq_zero
    elevenRealField_finrank elevenRealField_discr_le

end Proofs.Beal
