module

public import Proofs.Beal.ElevenConjugates
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.NormNum

/-!
# The real quintic field in the eleventh-power descent

The maximal real subfield of the eleventh cyclotomic field is totally real of degree
five. Its integral trace satisfies the polynomial used in the quadratic factorization.
The discriminant bound follows by descending the cyclotomic discriminant through the
quadratic extension.
-/

@[expose] public section

namespace Proofs.Beal

open NumberField

abbrev ElevenCyclotomic := CyclotomicField 11 ℚ
abbrev ElevenRealField := ↥(maximalRealSubfield ElevenCyclotomic)

private instance : NeZero ((11 : ℕ) : ℚ) := ⟨by norm_num⟩

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

instance elevenCyclotomic_isCyclotomic : IsCyclotomicExtension {11} ℚ ElevenCyclotomic :=
  CyclotomicField.isCyclotomicExtension 11 ℚ

instance elevenCyclotomic_isCM : IsCMField ElevenCyclotomic :=
  IsCyclotomicExtension.Rat.isCMField ElevenCyclotomic (S := {11}) ⟨11, rfl, by decide⟩

theorem elevenRealField_finrank : Module.finrank ℚ ElevenRealField = 5 := by
  have h := Module.finrank_mul_finrank ℚ ElevenRealField ElevenCyclotomic
  rw [Algebra.IsQuadraticExtension.finrank_eq_two ElevenRealField ElevenCyclotomic,
    IsCyclotomicExtension.Rat.finrank 11 ElevenCyclotomic, Nat.totient_prime (by decide)] at h
  omega

noncomputable abbrev zetaEleven := IsCyclotomicExtension.zeta 11 ℚ ElevenCyclotomic

theorem zetaEleven_primitive : IsPrimitiveRoot zetaEleven 11 :=
  IsCyclotomicExtension.zeta_spec 11 ℚ ElevenCyclotomic

noncomputable def realTraceElement : ElevenRealField :=
  ⟨zetaEleven + zetaEleven⁻¹, by
    intro φ
    have h : (φ zetaEleven)^11 = 1 := by rw [← map_pow, zetaEleven_primitive.pow_eq_one, map_one]
    have hc : star (φ zetaEleven) = (φ zetaEleven)⁻¹ :=
      (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h (by decide))).symm
    rw [map_add, map_inv₀, star_add, star_inv₀, hc, inv_inv, add_comm]⟩

/-- The algebraic integer ζ + ζ⁻¹ in the maximal real subfield. -/
noncomputable def elevenRealTrace : 𝓞 ElevenRealField :=
  ⟨realTraceElement, isIntegral_algebraMap_iff (B := ElevenCyclotomic) |>.mp
    (show IsIntegral ℤ (zetaEleven + zetaEleven⁻¹) from
      (zetaEleven_primitive.isIntegral (by decide)).add (zetaEleven_primitive.inv.isIntegral (by decide)))⟩

theorem elevenRealTrace_eq_zero : elevenTracePolynomial elevenRealTrace = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  exact elevenTracePolynomial_eq_zero zetaEleven_primitive

/-- The real discriminant squared divides the full discriminant 11⁹. -/
theorem elevenRealField_discr_le : (discr ElevenRealField).natAbs ≤ 11^4 := by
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
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Proofs.Beal
