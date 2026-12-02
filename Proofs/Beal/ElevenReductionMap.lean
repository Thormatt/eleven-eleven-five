module

public import Proofs.Beal.ElevenTraceField
public import Proofs.Beal.ElevenUnits

/-!
# Reduction of quintic integers into the residue algebra modulo 25

The full cyclotomic integer ring is generated over ℤ by its primitive eleventh
root. The explicit residue element satisfies that root's cyclotomic polynomial,
so evaluation defines a map on every algebraic integer in the full field.
Restriction gives the required map on the real subfield.
-/

@[expose] public section

namespace Proofs.Beal

open NumberField Polynomial ElevenUnits

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem residue_eval_minpoly :
    aeval residueZeta (minpoly ℤ zetaEleven_primitive.integralPowerBasis.gen) = 0 := by
  rw [IsPrimitiveRoot.integralPowerBasis_gen,
    ← minpoly.algebraMap_eq (B' := ElevenCyclotomic) (RingOfIntegers.coe_injective (K := ElevenCyclotomic))]
  change aeval residueZeta (minpoly ℤ zetaEleven) = 0
  have hz : minpoly ℤ zetaEleven = cyclotomic 11 ℤ :=
    (cyclotomic_eq_minpoly zetaEleven_primitive (by decide)).symm
  rw [hz, cyclotomic_prime]
  simpa only [map_sum, map_pow, aeval_X] using residueZeta_geom

/-- Evaluate cyclotomic integers at the explicit eleventh root modulo 25. -/
noncomputable def elevenCyclotomicReduction : (𝓞 ElevenCyclotomic) →ₐ[ℤ] ResidueRing :=
  zetaEleven_primitive.integralPowerBasis.lift residueZeta residue_eval_minpoly

theorem elevenCyclotomicReduction_zeta :
    elevenCyclotomicReduction zetaEleven_primitive.toInteger = residueZeta := by
  rw [← zetaEleven_primitive.integralPowerBasis_gen]
  exact PowerBasis.lift_gen _ _ _

/-- Reduce a real quintic integer into the explicit degree-five ring modulo 25. -/
noncomputable def elevenReduction : (𝓞 ElevenRealField) →+* ResidueRing :=
  elevenCyclotomicReduction.toRingHom.comp (algebraMap (𝓞 ElevenRealField) (𝓞 ElevenCyclotomic))

@[simp] theorem elevenReduction_trace : elevenReduction elevenRealTrace = residueTrace := by
  have h : algebraMap (𝓞 ElevenRealField) (𝓞 ElevenCyclotomic) elevenRealTrace =
      zetaEleven_primitive.toInteger + zetaEleven_primitive.toInteger^10 := by
    apply Subtype.ext
    change zetaEleven + zetaEleven⁻¹ = zetaEleven + zetaEleven^10
    congr 1
    apply inv_eq_of_mul_eq_one_left
    simpa only [← pow_succ] using zetaEleven_primitive.pow_eq_one
  change elevenCyclotomicReduction (algebraMap _ _ elevenRealTrace) = _
  rw [h, map_add, map_pow, elevenCyclotomicReduction_zeta, residueZeta_trace]

end Proofs.Beal
