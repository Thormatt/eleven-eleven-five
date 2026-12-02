module

public import Proofs.Beal.ElevenSelmerField
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The monic affine C3 coordinate ring and its finite branch ideal

For y² = x⁵ − c, reduction at y = 0 sends a(x)+b(x)y to a modulo x⁵ − c.
Its kernel is (y). If the quintic is irreducible, this is the unique prime
above the quintic in the polynomial ring.
-/

@[expose] public section

namespace Proofs.Beal.ElevenAffineRing

open Polynomial Ideal

variable {k : Type*} [Field k]

noncomputable abbrev branchPolynomial (c : k) : k[X] := X^5 - C c

noncomputable abbrev CoordinateRing (c : k) := QuadraticAlgebra k[X] (branchPolynomial c) 0

noncomputable abbrev ordinate (c : k) : CoordinateRing c := QuadraticAlgebra.omega

theorem ordinate_sq (c : k) :
    ordinate c ^ 2 = algebraMap k[X] (CoordinateRing c) (branchPolynomial c) := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

noncomputable abbrev branchIdeal (c : k) : Ideal (CoordinateRing c) := span {ordinate c}

/-- Set the ordinate equal to zero and take the abscissa modulo the branch polynomial. -/
noncomputable def branchReduction (c : k) : CoordinateRing c →+* AdjoinRoot (branchPolynomial c) where
  toFun z := AdjoinRoot.mk (branchPolynomial c) z.re
  map_zero' := map_zero (AdjoinRoot.mk (branchPolynomial c))
  map_one' := map_one (AdjoinRoot.mk (branchPolynomial c))
  map_add' a b := map_add (AdjoinRoot.mk (branchPolynomial c)) a.re b.re
  map_mul' a b := by
    change AdjoinRoot.mk (branchPolynomial c)
      (a.re*b.re + branchPolynomial c*a.im*b.im) = _
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

@[simp] theorem branchReduction_apply (c : k) (z : CoordinateRing c) :
    branchReduction c z = AdjoinRoot.mk (branchPolynomial c) z.re := rfl

theorem branchReduction_surjective (c : k) : Function.Surjective (branchReduction c) := by
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨QuadraticAlgebra.C p, rfl⟩

theorem branchReduction_ker (c : k) : RingHom.ker (branchReduction c) = branchIdeal c := by
  apply le_antisymm
  · intro z hz
    change AdjoinRoot.mk (branchPolynomial c) z.re = 0 at hz
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hz
    rw [branchIdeal, mem_span_singleton]
    refine ⟨⟨z.im, q⟩, ?_⟩
    rw [QuadraticAlgebra.omega_mul_mk, zero_mul, add_zero, ← hq]
  · rw [branchIdeal, span_singleton_le_iff_mem]
    change AdjoinRoot.mk (branchPolynomial c) 0 = 0
    exact map_zero _

/-- The quotient coordinate ring at the branch ideal is the branch-root algebra. -/
noncomputable def branchQuotientEquiv (c : k) :
    ((CoordinateRing c) ⧸ branchIdeal c) ≃+* AdjoinRoot (branchPolynomial c) :=
  (Ideal.quotEquivOfEq (branchReduction_ker c).symm).trans
    (RingHom.quotientKerEquivOfSurjective (branchReduction_surjective c))

theorem branchIdeal_isMaximal (c : k) (hf : Irreducible (branchPolynomial c)) :
    (branchIdeal c).IsMaximal := by
  have : Fact (Irreducible (branchPolynomial c)) := ⟨hf⟩
  rw [← branchReduction_ker]
  exact RingHom.ker_isMaximal_of_surjective (branchReduction c) (branchReduction_surjective c)

theorem branchIdeal_liesOver (c : k) :
    (branchIdeal c).LiesOver (span {branchPolynomial c}) := by
  constructor
  ext p
  rw [mem_span_singleton, mem_under, ← branchReduction_ker, RingHom.mem_ker]
  change _ ↔ AdjoinRoot.mk (branchPolynomial c) p = 0
  exact AdjoinRoot.mk_eq_zero.symm

theorem branch_primesOver (c : k) (hf : Irreducible (branchPolynomial c)) :
    (span {branchPolynomial c}).primesOver (CoordinateRing c) = {branchIdeal c} := by
  have hm := branchIdeal_isMaximal c hf
  ext P
  constructor
  · intro h
    have hp : P.IsPrime := h.1
    have : P.LiesOver (span {branchPolynomial c}) := h.2
    have hF : algebraMap k[X] (CoordinateRing c) (branchPolynomial c) ∈ P :=
      (P.mem_of_liesOver (span {branchPolynomial c}) _).mp (subset_span (by simp))
    rw [← ordinate_sq] at hF
    apply Eq.symm
    apply hm.eq_of_le hp.ne_top
    rw [branchIdeal, span_singleton_le_iff_mem]
    exact hp.mem_of_pow_mem 2 hF
  · rintro rfl
    exact ⟨hm.isPrime, branchIdeal_liesOver c⟩

/-- Reduction at the prime of the actual C3 curve lands in its degree-25 field. -/
noncomputable def elevenBranchReduction : CoordinateRing elevenCurveConstant →+* ElevenSelmerField :=
  elevenCurveRootEquiv.toRingEquiv.toRingHom.comp (branchReduction elevenCurveConstant)

@[simp] theorem elevenBranchReduction_apply (z : CoordinateRing elevenCurveConstant) :
    elevenBranchReduction z = aeval elevenSelmerTheta z.re := rfl

theorem elevenBranchReduction_surjective : Function.Surjective elevenBranchReduction :=
  elevenCurveRootEquiv.surjective.comp (branchReduction_surjective elevenCurveConstant)

theorem elevenBranchReduction_ker :
    RingHom.ker elevenBranchReduction = branchIdeal elevenCurveConstant := by
  ext z
  rw [← branchReduction_ker, RingHom.mem_ker, RingHom.mem_ker]
  exact map_eq_zero_iff elevenCurveRootEquiv elevenCurveRootEquiv.injective

theorem eleven_branch_primesOver :
    (span {branchPolynomial elevenCurveConstant}).primesOver (CoordinateRing elevenCurveConstant) =
      {branchIdeal elevenCurveConstant} :=
  branch_primesOver elevenCurveConstant elevenCurve_quintic_irreducible

end Proofs.Beal.ElevenAffineRing
