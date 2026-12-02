module

public import Proofs.Beal.ElevenFrobenius
public import Proofs.Beal.ElevenReductionMap
public import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.LinearCombination

/-! # The degree-25 field of the genus-two descent

Over the real quintic field, the element b satisfies b⁵ = 2/u, where
u² = 2+t. Reduction modulo 25 detects that 2/u has no fifth root in
the base field.
-/

@[expose] public section

namespace Proofs.Beal

open NumberField Polynomial ElevenUnits

/-- Integral expression for 2/u in terms of t = ζ + ζ⁻¹. -/
def elevenRadicand {R : Type*} [CommRing R] (t : R) : R := -2*t^4 + 6*t^2 - 2

/-- The quintic relation used to write the absolute polynomial in terms of b⁵. -/
theorem elevenRadicand_poly {R : Type*} [CommRing R] {t : R}
    (ht : elevenTracePolynomial t = 0) :
    let d := elevenRadicand t
    d^5 + 6*d^4 - 12*d^3 - 32*d^2 + 16*d + 32 = 0 := by
  unfold elevenTracePolynomial at ht
  simp only [elevenRadicand]
  linear_combination (-32*t^15 + 32*t^14 + 320*t^13 - 288*t^12 - 1184*t^11 +
    928*t^10 + 1888*t^9 - 1184*t^8 - 896*t^7 + 224*t^6 - 704*t^5 +
    576*t^4 + 704*t^3 - 288*t^2 - 96*t + 32) * ht

/-- The squared relation b¹⁰(2+t) = 4 after substituting the fifth power of b. -/
theorem elevenRadicand_square {R : Type*} [CommRing R] {t : R}
    (ht : elevenTracePolynomial t = 0) : (2+t) * (elevenRadicand t)^2 = 4 := by
  unfold elevenTracePolynomial at ht
  simp only [elevenRadicand]
  linear_combination (4*t^4 + 4*t^3 - 12*t^2 - 8*t + 4) * ht

private def radCoords : Coords := ⟨-2, 0, 6, 0, -2⟩
private def bits3125 : List Bool := [true,false,true,false,true,true,false,false,false,false,true,true]

private theorem radCoords_eval : Coords.eval residueTrace radCoords = elevenRadicand residueTrace := by
  simp only [Coords.eval, radCoords, elevenRadicand, map_neg, map_ofNat, map_zero, zero_mul]
  ring

private theorem residue_radicand_not_fifth (w : ResidueRing) :
    w^5 ≠ elevenRadicand residueTrace := by
  intro h
  have hfix : (w^5)^3125 = w^5 := by
    rw [← pow_mul]
    exact residue_fifth_fixed w
  rw [h, ← radCoords_eval] at hfix
  have hcoords : Coords.powBits radCoords bits3125 = radCoords := residue_coords_injective (by
    simpa only [Coords.eval_powBits residueTrace residueTrace_isRoot,
      show Coords.bitsValue bits3125 = 3125 by decide] using hfix)
  exact (by decide +kernel : Coords.powBits radCoords bits3125 ≠ radCoords) hcoords

private theorem coe_radicand :
    ((elevenRadicand elevenRealTrace : 𝓞 ElevenRealField) : ElevenRealField) =
      elevenRadicand realTraceElement := by
  change (algebraMap (𝓞 ElevenRealField) ElevenRealField) (elevenRadicand elevenRealTrace) = _
  simp only [elevenRadicand, map_add, map_sub, map_pow, map_neg, map_mul, map_ofNat]
  rfl

theorem elevenRadicand_not_fifth (w : ElevenRealField) :
    w^5 ≠ elevenRadicand realTraceElement := by
  intro h
  let d : 𝓞 ElevenRealField := elevenRadicand elevenRealTrace
  have hi : IsIntegral ℤ (w^5) := h ▸ coe_radicand ▸ d.property
  let v : 𝓞 ElevenRealField := ⟨w, IsIntegral.of_pow (by decide : 0 < 5) hi⟩
  have hv : v^5 = d := Subtype.ext (h.trans coe_radicand.symm)
  apply residue_radicand_not_fifth (elevenReduction v)
  simpa only [d, elevenRadicand, map_pow, map_sub, map_add, map_mul, map_ofNat, map_neg,
    elevenReduction_trace] using congrArg elevenReduction hv

noncomputable abbrev elevenSelmerPolynomial : ElevenRealField[X] :=
  X^5 - C (elevenRadicand realTraceElement)

instance elevenSelmer_irreducible : Fact (Irreducible elevenSelmerPolynomial) :=
  ⟨irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5) elevenRadicand_not_fifth⟩

abbrev ElevenSelmerField := AdjoinRoot elevenSelmerPolynomial

instance elevenSelmer_finite : FiniteDimensional ElevenRealField ElevenSelmerField :=
  (AdjoinRoot.powerBasis elevenSelmer_irreducible.out.ne_zero).finite

instance elevenSelmer_numberField : NumberField ElevenSelmerField where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ElevenRealField _).injective
  to_finiteDimensional := Module.Finite.trans ElevenRealField ElevenSelmerField

theorem elevenSelmerField_finrank : Module.finrank ℚ ElevenSelmerField = 25 := by
  have h : Module.finrank ElevenRealField ElevenSelmerField = 5 := by
    rw [show Module.finrank ElevenRealField ElevenSelmerField = elevenSelmerPolynomial.natDegree
      from finrank_quotient_span_eq_natDegree, natDegree_X_pow_sub_C]
  rw [← Module.finrank_mul_finrank ℚ ElevenRealField ElevenSelmerField, elevenRealField_finrank, h]

noncomputable abbrev elevenSelmerGenerator : ElevenSelmerField := AdjoinRoot.root elevenSelmerPolynomial

theorem elevenSelmerGenerator_pow :
    elevenSelmerGenerator^5 = algebraMap ElevenRealField ElevenSelmerField (elevenRadicand realTraceElement) := by
  rw [AdjoinRoot.algebraMap_eq]
  have h := AdjoinRoot.mk_self (f := elevenSelmerPolynomial)
  change AdjoinRoot.mk elevenSelmerPolynomial (X^5 - C _) = 0 at h
  simpa only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] using h

theorem realTrace_zero : elevenTracePolynomial realTraceElement = 0 := by
  have h := congrArg (algebraMap (𝓞 ElevenRealField) ElevenRealField) elevenRealTrace_eq_zero
  have ht : algebraMap (𝓞 ElevenRealField) ElevenRealField elevenRealTrace = realTraceElement := rfl
  simpa only [elevenTracePolynomial, map_pow, map_sub, map_add, map_ofNat, map_mul,
    map_one, map_zero, ht] using h

theorem elevenSelmerGenerator_square_relation :
    algebraMap ElevenRealField ElevenSelmerField (2 + realTraceElement) *
      elevenSelmerGenerator^10 = 4 := by
  rw [show elevenSelmerGenerator^10 = (elevenSelmerGenerator^5)^2 by ring,
    elevenSelmerGenerator_pow, ← map_pow, ← map_mul, elevenRadicand_square realTrace_zero, map_ofNat]

theorem elevenSelmerGenerator_ne_zero : elevenSelmerGenerator ≠ 0 := by
  intro h
  have hrel := elevenSelmerGenerator_square_relation
  rw [h, zero_pow (by decide : 10 ≠ 0), mul_zero] at hrel
  exact (by norm_num : (0 : ElevenSelmerField) ≠ 4) hrel

/-- The root of the monic genus-two model in the explicit extension. -/
noncomputable def elevenSelmerTheta : ElevenSelmerField :=
  algebraMap ElevenRealField ElevenSelmerField (2-realTraceElement) / elevenSelmerGenerator^2

theorem elevenSelmerTheta_pow : elevenSelmerTheta^5 =
    algebraMap ElevenRealField ElevenSelmerField ((2-realTraceElement)^5 * (2+realTraceElement) / 4) := by
  unfold elevenSelmerTheta
  rw [div_pow, ← pow_mul, map_div₀, map_mul, map_ofNat, map_pow]
  field_simp [elevenSelmerGenerator_ne_zero]
  linear_combination -(algebraMap ElevenRealField ElevenSelmerField (2 - realTraceElement))^5 *
    elevenSelmerGenerator_square_relation

/-- Multiplying the Kummer value x−θ by the square b² gives the coordinates in the B13 verifier. -/
theorem elevenSelmer_kummer_coordinates (X : ElevenRealField) :
    let ι := algebraMap ElevenRealField ElevenSelmerField
    elevenSelmerGenerator^2 * (ι ((2-realTraceElement) * X) - elevenSelmerTheta) =
      ι (2-realTraceElement) * (elevenSelmerGenerator^2 * ι X - 1) := by
  dsimp only
  rw [elevenSelmerTheta, map_mul]
  field_simp [elevenSelmerGenerator_ne_zero]

/-- The constant term in the equation y² = x⁵ − (2−t)⁵(2+t)/4. -/
noncomputable abbrev elevenCurveConstant : ElevenRealField :=
  (2 - realTraceElement)^5 * (2 + realTraceElement) / 4

/-- The branch polynomial is irreducible over the real quintic base field. -/
theorem elevenCurve_quintic_irreducible :
    Irreducible (X^5 - C elevenCurveConstant) := by
  have hq : 2 - realTraceElement ≠ 0 := by
    intro he
    have ht := realTrace_zero
    rw [← sub_eq_zero.mp he] at ht
    norm_num [elevenTracePolynomial] at ht
  let d := elevenRadicand realTraceElement
  have hd2 : (2 + realTraceElement) * d^2 = 4 := elevenRadicand_square realTrace_zero
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5)
  intro x hx
  let s := x / (2 - realTraceElement)
  have hs : s^5 * d^2 = 1 := by
    dsimp only [s]
    rw [div_pow, hx]
    unfold elevenCurveConstant
    field_simp [hq]
    linear_combination hd2
  apply elevenRadicand_not_fifth (s^2 * d)
  change (s^2 * d)^5 = d
  calc
    (s^2 * d)^5 = (s^5 * d^2)^2 * d := by ring
    _ = d := by rw [hs, one_pow, one_mul]

/-- A solution in the rational disk yields a point of the monic odd-degree model.
The coordinate formula covers the entire disk, including its central point. -/
theorem eleven_monic_point_of_disk (X : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement) * (2 * (z : ElevenRealField)) * (2 * (z : ElevenRealField)+1) = X^5-1) :
    let q := 2-realTraceElement
    (q^3 * (1+4*(z : ElevenRealField)) / 2)^2 = (q*X)^5-elevenCurveConstant := by
  dsimp only [elevenCurveConstant]
  linear_combination (2-realTraceElement)^5 * h

/-- The field used for square classes is the root field of the branch polynomial,
with its root identified with θ. -/
noncomputable def elevenCurveRootEquiv :
    AdjoinRoot (X^5 - C elevenCurveConstant) ≃ₐ[ElevenRealField] ElevenSelmerField := by
  let f : ElevenRealField[X] := X^5 - C elevenCurveConstant
  letI : Fact (Irreducible f) := ⟨elevenCurve_quintic_irreducible⟩
  letI : FiniteDimensional ElevenRealField (AdjoinRoot f) :=
    (AdjoinRoot.powerBasis elevenCurve_quintic_irreducible.ne_zero).finite
  let g := AdjoinRoot.liftAlgHom f (Algebra.ofId ElevenRealField ElevenSelmerField)
    elevenSelmerTheta (by
      simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      exact elevenSelmerTheta_pow)
  apply AlgEquiv.ofBijective g
  refine ⟨g.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap) ?_).mp g.injective⟩
  change Module.finrank ElevenRealField (AdjoinRoot f) =
    Module.finrank ElevenRealField (AdjoinRoot elevenSelmerPolynomial)
  rw [show Module.finrank ElevenRealField (AdjoinRoot f) = f.natDegree from finrank_quotient_span_eq_natDegree,
    show Module.finrank ElevenRealField (AdjoinRoot elevenSelmerPolynomial) = elevenSelmerPolynomial.natDegree from finrank_quotient_span_eq_natDegree]
  simp only [f, elevenSelmerPolynomial, natDegree_X_pow_sub_C]

end Proofs.Beal
