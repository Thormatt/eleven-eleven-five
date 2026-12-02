module

public import Proofs.Beal.ElevenDyadicPrime
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.NormNum

/-! # A discriminant bound for the degree-25 descent field

The relative generator `b` of the degree-25 field `L` over the real quintic field `K`
is integral with relative minimal polynomial `X⁵ - d`. Its derivative value `5 b⁴`
lies in the relative different ideal, so the norm of that ideal divides
`N(5 b⁴) = 5²⁵ · N(b)⁴`, and `|N(b)| = 32`. The tower formula
`|d_L| = N(𝔇_{L/K}) · |d_K|⁵` with `|d_K| ∣ 11⁴` then gives
`d_L ∣ 2²⁰ · 5²⁵ · 11²⁰`. (PARI/GP reports equality.)
-/

@[expose] public section

namespace Proofs.Beal

open NumberField Polynomial

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The real quintic discriminant divides `11⁴` (the square of it divides `11⁹`). -/
theorem elevenRealField_natAbs_discr_dvd : (discr ElevenRealField).natAbs ∣ 11^4 := by
  have hfull : (discr ElevenCyclotomic).natAbs = 11^9 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 11 ElevenCyclotomic]
    norm_num
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    ElevenRealField (𝓞 ElevenRealField) ElevenCyclotomic (𝓞 ElevenCyclotomic)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two, hfull] at h
  have hs : (discr ElevenRealField).natAbs^2 ∣ 11^9 := h ▸ dvd_mul_left _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (p := 11) (by decide)).mp
    ((dvd_pow_self (discr ElevenRealField).natAbs (by decide : 2 ≠ 0)).trans hs)
  rw [hk, ← pow_mul] at hs
  have hk2 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 11)).mp hs
  rw [hk]
  exact Nat.pow_dvd_pow 11 (by omega)

theorem elevenSelmerField_relative_finrank :
    Module.finrank ElevenRealField ElevenSelmerField = 5 := by
  rw [show Module.finrank ElevenRealField ElevenSelmerField = elevenSelmerPolynomial.natDegree
    from finrank_quotient_span_eq_natDegree, natDegree_X_pow_sub_C]

/-- The relative minimal polynomial of the integral generator over `𝓞 K`. -/
theorem elevenSelmerIntegral_minpoly :
    minpoly (𝓞 ElevenRealField) elevenSelmerIntegral =
      X^5 - C (elevenRadicand elevenRealTrace) := by
  apply Polynomial.map_injective (algebraMap (𝓞 ElevenRealField) ElevenRealField)
    (FaithfulSMul.algebraMap_injective _ _)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ElevenRealField ElevenSelmerField
    (Algebra.IsIntegral.isIntegral (R := 𝓞 ElevenRealField) elevenSelmerIntegral)]
  rw [show algebraMap (𝓞 ElevenSelmerField) ElevenSelmerField elevenSelmerIntegral =
      AdjoinRoot.root elevenSelmerPolynomial from rfl, AdjoinRoot.minpoly_root elevenSelmer_irreducible.out.ne_zero,
    (monic_X_pow_sub_C _ (by decide : 5 ≠ 0)).leadingCoeff, inv_one, C_1, mul_one]
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rfl

/-- The derivative value `5 b⁴` of the relative minimal polynomial lies in the relative
different ideal. -/
theorem elevenSelmerIntegral_derivative_mem :
    (5 : 𝓞 ElevenSelmerField) * elevenSelmerIntegral^4 ∈
      differentIdeal (𝓞 ElevenRealField) (𝓞 ElevenSelmerField) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 ElevenRealField) ElevenRealField
    ElevenSelmerField elevenSelmerIntegral (by
      rw [show algebraMap (𝓞 ElevenSelmerField) ElevenSelmerField elevenSelmerIntegral =
        AdjoinRoot.root elevenSelmerPolynomial from rfl]
      exact AdjoinRoot.adjoinRoot_eq_top)
  rw [elevenSelmerIntegral_minpoly] at h
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_pow,
    aeval_X, aeval_C] at h
  convert h using 2
  rw [show ((5 : ℕ) : 𝓞 ElevenRealField) = 5 by norm_num, map_ofNat]

theorem elevenSelmerIntegral_derivative_abs_norm :
    (Algebra.norm ℤ ((5 : 𝓞 ElevenSelmerField) * elevenSelmerIntegral^4)).natAbs =
      5^25 * 2^20 := by
  rw [map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, elevenSelmerIntegral_abs_norm,
    show (5 : 𝓞 ElevenSelmerField) = algebraMap ℤ _ 5 from (map_ofNat _ 5).symm,
    Algebra.norm_algebraMap, RingOfIntegers.rank, elevenSelmerField_finrank]
  norm_num

/-- `|d_L|` divides `2²⁰ · 5²⁵ · 11²⁰`. -/
theorem elevenSelmerField_natAbs_discr_dvd :
    (discr ElevenSelmerField).natAbs ∣ 2^20 * 5^25 * 11^20 := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    ElevenRealField (𝓞 ElevenRealField) ElevenSelmerField (𝓞 ElevenSelmerField)
  rw [elevenSelmerField_relative_finrank] at h
  rw [h, show 2^20 * 5^25 * 11^20 = (5^25 * 2^20) * (11^4)^5 by norm_num]
  apply mul_dvd_mul
  · rw [← elevenSelmerIntegral_derivative_abs_norm, ← Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem _).mpr elevenSelmerIntegral_derivative_mem)
  · exact pow_dvd_pow_of_dvd elevenRealField_natAbs_discr_dvd 5

/-- The discriminant of the degree-25 field divides `2²⁰ · 5²⁵ · 11²⁰`. -/
theorem elevenSelmerField_discr_dvd : discr ElevenSelmerField ∣ 2^20 * 5^25 * 11^20 :=
  Int.natAbs_dvd.mp (by exact_mod_cast elevenSelmerField_natAbs_discr_dvd)

theorem elevenSelmerField_discr_le : (discr ElevenSelmerField).natAbs ≤ 2^20 * 5^25 * 11^20 :=
  Nat.le_of_dvd (by norm_num) elevenSelmerField_natAbs_discr_dvd

end Proofs.Beal
