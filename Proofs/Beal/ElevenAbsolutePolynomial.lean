module

public import Proofs.Beal.ElevenSelmerField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree

/-! # The absolute defining polynomial of the descent field

The radicand generates the real quintic field. An integral rational value would
give a root of its quintic modulo three. Since the radicand is the fifth power
of the relative generator, that generator also generates the absolute field.
-/

@[expose] public section

namespace Proofs.Beal

open Polynomial IntermediateField

theorem elevenRadicand_adjoin_eq_top :
    ℚ⟮elevenRadicand realTraceElement⟯ = ⊤ := by
  let d := elevenRadicand realTraceElement
  have hi : IsIntegral ℤ d := (elevenRadicand elevenRealTrace).property
  have hn : d ∉ (⊥ : IntermediateField ℚ ElevenRealField) := by
    intro hd
    obtain ⟨z, hz⟩ := hi.mem_range_ratCast_iff.mp (mem_bot.mp hd)
    have heq := elevenRadicand_poly realTrace_zero
    change d^5 + 6*d^4 - 12*d^3 - 32*d^2 + 16*d + 32 = 0 at heq
    rw [← hz] at heq
    have hz' : z^5 + 6*z^4 - 12*z^3 - 32*z^2 + 16*z + 32 = 0 := by exact_mod_cast heq
    have hmod := congrArg (Int.castRingHom (ZMod 3)) hz'
    have hnone : ∀ x : ZMod 3, x^5 + 6*x^4 - 12*x^3 - 32*x^2 + 16*x + 32 ≠ 0 := by
      decide +kernel
    exact hnone ((Int.castRingHom (ZMod 3)) z) (by simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat,
      map_zero] using hmod)
  have hs := isSimpleOrder_of_finrank_prime ℚ ElevenRealField
    (by rw [elevenRealField_finrank]; decide)
  exact (hs.eq_bot_or_eq_top ℚ⟮d⟯).resolve_left fun h ↦ hn (adjoin_simple_eq_bot_iff.mp h)

/-- The relative fifth root is a primitive element over the rationals. -/
theorem elevenSelmerGenerator_adjoin_eq_top : ℚ⟮elevenSelmerGenerator⟯ = ⊤ := by
  let S := ℚ⟮elevenSelmerGenerator⟯
  have hb : elevenSelmerGenerator ∈ S := mem_adjoin_simple_self ℚ elevenSelmerGenerator
  let f := IsScalarTower.toAlgHom ℚ ElevenRealField ElevenSelmerField
  have hbase : ℚ⟮elevenRadicand realTraceElement⟯ ≤ S.comap f := by
    apply adjoin_simple_le_iff.mpr
    change algebraMap ElevenRealField ElevenSelmerField _ ∈ S
    rw [← elevenSelmerGenerator_pow]
    exact S.pow_mem hb 5
  rw [elevenRadicand_adjoin_eq_top] at hbase
  have hcoef (a : ElevenRealField) : algebraMap ElevenRealField ElevenSelmerField a ∈ S :=
    hbase mem_top
  apply top_unique
  intro x hx
  clear hx
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      exact S.mul_mem (hcoef a) (S.toSubalgebra.pow_mem hb n)

/-- The degree-25 polynomial in the B13 descent presentation. -/
noncomputable def elevenAbsolutePolynomial : ℚ[X] :=
  X^25 + 6*X^20 - 12*X^15 - 32*X^10 + 16*X^5 + 32

/-- The B13 polynomial is the absolute minimal polynomial of the chosen generator. -/
theorem elevenSelmerGenerator_minpoly :
    minpoly ℚ elevenSelmerGenerator = elevenAbsolutePolynomial := by
  have hi := IsIntegral.of_finite ℚ elevenSelmerGenerator
  have hdeg : (minpoly ℚ elevenSelmerGenerator).natDegree = 25 := by
    rw [← adjoin.finrank hi, elevenSelmerGenerator_adjoin_eq_top, finrank_top',
      elevenSelmerField_finrank]
  have hroot : aeval elevenSelmerGenerator elevenAbsolutePolynomial = 0 := by
    have hp := congrArg (algebraMap ElevenRealField ElevenSelmerField)
      (elevenRadicand_poly realTrace_zero)
    change (algebraMap ElevenRealField ElevenSelmerField) (_^5 + 6*_^4 - 12*_^3 -
      32*_^2 + 16*_ + 32) = _ at hp
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero,
      ← elevenSelmerGenerator_pow, ← pow_mul] at hp
    simpa only [elevenAbsolutePolynomial, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X]
      using hp
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) _ (minpoly.dvd ℚ _ hroot)
  · rw [hdeg]
    unfold elevenAbsolutePolynomial
    compute_degree
  · unfold elevenAbsolutePolynomial
    monicity <;> decide

end Proofs.Beal
