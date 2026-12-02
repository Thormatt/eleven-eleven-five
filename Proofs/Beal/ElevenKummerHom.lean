module

public import Proofs.Beal.ElevenBranchSymbol
public import Proofs.Beal.ElevenNormSymbol
public import Proofs.Beal.ElevenAffineDedekind
public import Proofs.Beal.ElevenSelmerUnits
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! # The ideal-norm Kummer homomorphism for the monic C3 curve

The normalized branch symbol is invariant under changing a polynomial generator
by a unit. It therefore evaluates the relative norm of a nonzero affine ideal.
Passing to square classes kills principal ideals and gives a class-group map.
-/

@[expose] public section

namespace Proofs.Beal.ElevenKummerHom

open Polynomial ElevenAffineRing ElevenBranchSymbol ElevenSelmerUnits
open scoped nonZeroDivisors

variable {k : Type*} [Field k]

theorem symbol_eq_of_associated (F : k[X]) [Fact (Irreducible F)]
    {p q : k[X]⁰} (hpq : Associated (p : k[X]) (q : k[X])) : symbol F p = symbol F q := by
  obtain ⟨u, hu⟩ := hpq
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨v, hv⟩ := ha
  let v' : k[X]⁰ := ⟨C (v : k), mem_nonZeroDivisors_of_ne_zero (by simp)⟩
  have hv' : (v' : k[X]) = u := (congrArg C hv).trans hau
  have heq : p * v' = q := Subtype.ext (by change (p : k[X]) * (v' : k[X]) = q; rwa [hv'])
  rw [← heq, map_mul, show symbol F v' = 1 from symbol_constant F v, mul_one]

section Descent

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {G : Type*} [Monoid G]

/-- A principal nonzero integral ideal, bundled for the class-group projection. -/
def principalIdeal (x : R) (hx : x ≠ 0) : (Ideal R)⁰ :=
  ⟨Ideal.span {x}, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using hx)⟩

theorem idealHom_eq_of_mk0_eq (f : (Ideal R)⁰ →* G)
    (hf : ∀ (x : R) (hx : x ≠ 0), f (principalIdeal x hx) = 1)
    {I J : (Ideal R)⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) : f I = f J := by
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have he : principalIdeal x hx * I = principalIdeal y hy * J := Subtype.ext hxy
  simpa only [map_mul, hf, one_mul] using congrArg f he

/-- Descend a multiplicative ideal invariant which is trivial on principal ideals. -/
noncomputable def descendIdealHom (f : (Ideal R)⁰ →* G)
    (hf : ∀ (x : R) (hx : x ≠ 0), f (principalIdeal x hx) = 1) : ClassGroup R →* G where
  toFun t := f (ClassGroup.mk0_surjective t).choose
  map_one' := by
    refine (idealHom_eq_of_mk0_eq f hf ?_).trans (map_one f)
    rw [(ClassGroup.mk0_surjective (1 : ClassGroup R)).choose_spec, map_one]
  map_mul' s t := by
    rw [← map_mul]
    apply idealHom_eq_of_mk0_eq f hf
    rw [map_mul, (ClassGroup.mk0_surjective (s*t)).choose_spec,
      (ClassGroup.mk0_surjective s).choose_spec, (ClassGroup.mk0_surjective t).choose_spec]

@[simp] theorem descendIdealHom_mk0 (f : (Ideal R)⁰ →* G)
    (hf : ∀ (x : R) (hx : x ≠ 0), f (principalIdeal x hx) = 1) (I : (Ideal R)⁰) :
    descendIdealHom f hf (ClassGroup.mk0 I) = f I :=
  idealHom_eq_of_mk0_eq f hf (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec

end Descent

variable (c : k) [hF : Fact (Irreducible (branchPolynomial c))] [IsDedekindDomain (CoordinateRing c)]

/-- A polynomial generator of the relative norm ideal. -/
noncomputable def normGenerator (I : (Ideal (CoordinateRing c))⁰) : k[X]⁰ :=
  ⟨Submodule.IsPrincipal.generator (Ideal.relNorm k[X] (I : Ideal (CoordinateRing c))),
    mem_nonZeroDivisors_of_ne_zero (fun h => nonZeroDivisors.coe_ne_zero I
      (Ideal.relNorm_eq_bot_iff.mp ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mpr h)))⟩

omit hF in
theorem span_normGenerator (I : (Ideal (CoordinateRing c))⁰) :
    Ideal.span {(normGenerator c I : k[X])} = Ideal.relNorm k[X] (I : Ideal (CoordinateRing c)) :=
  Ideal.span_singleton_generator _

theorem symbol_normGenerator_eq (I : (Ideal (CoordinateRing c))⁰) (p : k[X]⁰)
    (hp : Ideal.relNorm k[X] (I : Ideal (CoordinateRing c)) = Ideal.span {(p : k[X])}) :
    symbol (branchPolynomial c) (normGenerator c I) = symbol (branchPolynomial c) p :=
  symbol_eq_of_associated _ (Ideal.span_singleton_eq_span_singleton.mp ((span_normGenerator c I).trans hp))

/-- Evaluate the branch symbol on the polynomial norm of an integral ideal. -/
noncomputable def idealSymbol : (Ideal (CoordinateRing c))⁰ →* (AdjoinRoot (branchPolynomial c))ˣ where
  toFun I := symbol (branchPolynomial c) (normGenerator c I)
  map_one' := by
    refine (symbol_normGenerator_eq c 1 1 ?_).trans (map_one _)
    simp
  map_mul' I J := by
    refine (symbol_normGenerator_eq c (I * J) (normGenerator c I * normGenerator c J) ?_).trans
      (map_mul (symbol (branchPolynomial c)) _ _)
    change Ideal.relNorm k[X] ((I : Ideal (CoordinateRing c)) * (J : Ideal (CoordinateRing c))) =
      Ideal.span {(normGenerator c I : k[X]) * (normGenerator c J : k[X])}
    rw [map_mul, ← span_normGenerator c I, ← span_normGenerator c J, Ideal.span_singleton_mul_span_singleton]

theorem idealSymbol_principal (z : CoordinateRing c) (hz : z ≠ 0) :
    idealSymbol c (principalIdeal z hz) = symbol (branchPolynomial c) (ElevenNormSymbol.normNonzero z hz) := by
  apply symbol_normGenerator_eq
  change Ideal.relNorm k[X] (Ideal.span {z}) = Ideal.span {z.norm}
  rw [Ideal.relNorm_singleton, Algebra.intNorm_eq_norm, Algebra.norm_quadraticAlgebra_apply]

variable {L : Type*} [Field L]

theorem squareClass_map_of_isSquare {K : Type*} [Field K] (ℓ : K →+* L)
    {u : Kˣ} (hu : IsSquare u) : squareClass L (Units.map ℓ.toMonoidHom u) = 1 := by
  obtain ⟨v, hv⟩ := hu
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.map ℓ.toMonoidHom v, ?_⟩
  change (Units.map ℓ.toMonoidHom v)^2 = Units.map ℓ.toMonoidHom u
  rw [pow_two, hv, map_mul]

/-- The class of an ideal maps to the branch symbol of its norm generator, modulo squares.
A branch-field embedding allows evaluation in an explicitly presented target field. -/
noncomputable def kummerHomTo (ℓ : AdjoinRoot (branchPolynomial c) →+* L) :
    ClassGroup (CoordinateRing c) →* SquareClass L :=
  descendIdealHom (R := CoordinateRing c) (G := SquareClass L) ((squareClass L).comp ((Units.map ℓ.toMonoidHom).comp (idealSymbol c))) (by
    intro x hx
    simp only [MonoidHom.comp_apply, idealSymbol_principal]
    exact squareClass_map_of_isSquare ℓ (ElevenNormSymbol.symbol_norm_isSquare x hx))

@[simp] theorem kummerHomTo_mk0 (ℓ : AdjoinRoot (branchPolynomial c) →+* L)
    (I : (Ideal (CoordinateRing c))⁰) : kummerHomTo c ℓ (ClassGroup.mk0 I) =
      squareClass L (Units.map ℓ.toMonoidHom (idealSymbol c I)) :=
  descendIdealHom_mk0 (R := CoordinateRing c) (G := SquareClass L) _ _ I

theorem kummerHomTo_mk0_of_relNorm (ℓ : AdjoinRoot (branchPolynomial c) →+* L)
    (I : (Ideal (CoordinateRing c))⁰) (p : k[X]⁰)
    (hp : Ideal.relNorm k[X] (I : Ideal (CoordinateRing c)) = Ideal.span {(p : k[X])}) :
    kummerHomTo c ℓ (ClassGroup.mk0 I) =
      squareClass L (Units.map ℓ.toMonoidHom (symbol (branchPolynomial c) p)) := by
  rw [kummerHomTo_mk0]
  exact congrArg (fun u => squareClass L (Units.map ℓ.toMonoidHom u)) (symbol_normGenerator_eq c I p hp)

/-- The class-group homomorphism to the square classes of the branch field itself. -/
noncomputable def kummerHom : ClassGroup (CoordinateRing c) →* SquareClass (AdjoinRoot (branchPolynomial c)) :=
  kummerHomTo c (RingHom.id _)

local instance : Fact (Irreducible (branchPolynomial elevenCurveConstant)) :=
  ⟨elevenCurve_quintic_irreducible⟩

local instance : IsDedekindDomain (CoordinateRing elevenCurveConstant) :=
  ElevenAffineDedekind.isDedekindDomain _ elevenCurve_quintic_irreducible.squarefree
    elevenCurve_quintic_irreducible.not_isUnit

/-- The actual C3 affine class group maps to square classes of the degree-25 descent field. -/
noncomputable def elevenKummerHom :
    ClassGroup (CoordinateRing elevenCurveConstant) →* SquareClass ElevenSelmerField :=
  kummerHomTo elevenCurveConstant elevenCurveRootEquiv.toRingHom

theorem elevenKummerHom_mk0_of_relNorm (I : (Ideal (CoordinateRing elevenCurveConstant))⁰)
    (p : ElevenRealField[X]⁰)
    (hp : Ideal.relNorm ElevenRealField[X] (I : Ideal (CoordinateRing elevenCurveConstant)) =
      Ideal.span {(p : ElevenRealField[X])}) :
    elevenKummerHom (ClassGroup.mk0 I) = squareClass ElevenSelmerField (elevenSymbol p) :=
  kummerHomTo_mk0_of_relNorm elevenCurveConstant elevenCurveRootEquiv.toRingHom I p hp

end Proofs.Beal.ElevenKummerHom
