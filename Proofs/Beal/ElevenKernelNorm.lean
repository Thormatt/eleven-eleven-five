module

public import Proofs.Beal.ElevenClassSupport
public import Proofs.Beal.ElevenDyadicMatrix
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FinCases

/-! # The nonsquare relative norm of the exceptional dyadic kernel word

For the nine B35 representatives selected by the dyadic kernel vector, the product
multiplied by `-55` is a square. The witness is an explicit integral polynomial in the
absolute generator. This determines the sign of the absolute norm in degree 25.
-/

@[expose] public section

namespace Proofs.Beal.ElevenKernelNorm

open Polynomial ElevenCharacterTable ElevenDyadicMatrix ElevenSelmerUnits

/-- The actual product of the B35 representatives selected by the kernel vector. -/
noncomputable def kernelElement : ElevenSelmerFieldˣ := squareWord classRepresentative kernelWord

private def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

private def mulCoeffs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => addCoeffs (b.map (a * ·)) (0 :: mulCoeffs as b)

private def prodCoeffs : List (List ℤ) → List ℤ
  | [] => [1]
  | a :: as => mulCoeffs a (prodCoeffs as)

private def value {R : Type*} [CommRing R] (b : R) : List ℤ → R
  | [] => 0
  | c :: cs => c + b * value b cs

private theorem value_add {R : Type*} [CommRing R] (b : R) (a c : List ℤ) :
    value b (addCoeffs a c) = value b a + value b c := by
  induction a generalizing c with
  | nil => simp [addCoeffs, value]
  | cons a as ih => cases c <;> simp [addCoeffs, value, ih]; ring

private theorem value_scale {R : Type*} [CommRing R] (b : R) (s : ℤ) (a : List ℤ) :
    value b (a.map (s * ·)) = s * value b a := by
  induction a with
  | nil => simp [value]
  | cons c cs ih => simp [value, ih]; ring

private theorem value_mul {R : Type*} [CommRing R] (b : R) (a c : List ℤ) :
    value b (mulCoeffs a c) = value b a * value b c := by
  induction a with
  | nil => simp [value, mulCoeffs]
  | cons a as ih => simp only [mulCoeffs, value_add, value_scale, value, ih, Int.cast_zero]; ring

private theorem value_prod {R : Type*} [CommRing R] (b : R) (as : List (List ℤ)) :
    value b (prodCoeffs as) = (as.map (value b)).prod := by
  induction as with
  | nil => simp [value, prodCoeffs]
  | cons a as ih => simp [prodCoeffs, value_mul, ih]

private theorem value_aeval {R : Type*} [CommRing R] [Algebra ℤ R] (b : R) (cs : List ℤ) :
    aeval b (polynomialFromCoefficients cs) = value b cs := by
  induction cs with
  | nil => simp [polynomialFromCoefficients, value]
  | cons c cs ih => simp [polynomialFromCoefficients, value, ih]

private def selectedCoeffs : List (List ℤ) := List.ofFn fun i : Fin 22 =>
  if kernelWord i = 0 then [1] else characterCoefficients[i]

private theorem word_value : (kernelElement : ElevenSelmerField) =
    value elevenSelmerGenerator (prodCoeffs selectedCoeffs) := by
  simp only [kernelElement, squareWord, Units.coe_prod, Units.val_pow_eq_pow_val,
    classRepresentative_evaluates, characterPolynomial, value_aeval, value_prod, selectedCoeffs,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  apply Finset.prod_congr rfl
  intro j _
  generalize kernelWord j = e
  fin_cases e
  · change (value elevenSelmerGenerator _) ^ 0 = value elevenSelmerGenerator [1]
    simp [value]
  · change (value elevenSelmerGenerator _) ^ 1 = value elevenSelmerGenerator _
    exact pow_one _

private def modulus : List ℤ := [32,0,0,0,0,16,0,0,0,0,-32,0,0,0,0,-12,0,0,0,0,6,0,0,0,0,1]

private theorem modulus_zero : value elevenSelmerGenerator modulus = 0 := by
  have h := minpoly.aeval ℚ elevenSelmerGenerator
  rw [elevenSelmerGenerator_minpoly] at h
  simp only [elevenAbsolutePolynomial, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X] at h
  simp only [modulus, value, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  linear_combination h

/-- Integral square witness, scaled by `2²⁶` from the displayed coefficients. -/
private def rootCoeffs : List ℤ :=
  ([-288,-128,-16,-176,208,0,184,112,-104,-112,144,-4,24,180,-120,138,-76,-56,62,-58,17,-9,-9,5,-6]
    : List ℤ).map ((2 ^ 26 : ℤ) * ·)

private def dividend : List ℤ :=
  addCoeffs (mulCoeffs rootCoeffs rootCoeffs) ((prodCoeffs selectedCoeffs).map ((55 : ℤ) * ·))

/-- Long division by the monic degree-25 defining polynomial, starting at the leading term. -/
private def reversedQuotient : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: cs => c :: reversedQuotient n (addCoeffs cs (modulus.reverse.tail.map ((-c) * ·)))

private def quotientCoeffs : List ℤ := (reversedQuotient (dividend.length - 25) dividend.reverse).reverse

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem coefficient_identity : dividend = mulCoeffs modulus quotientCoeffs := by decide +kernel

/-- Multiplying the exceptional product by `-55` gives an explicitly certified square. -/
theorem kernelElement_square : ∃ w : ElevenSelmerField, (-55 : ElevenSelmerField) * kernelElement = w ^ 2 := by
  let w := value elevenSelmerGenerator rootCoeffs
  refine ⟨w, ?_⟩
  have h := congrArg (value elevenSelmerGenerator) coefficient_identity
  simp only [dividend, value_add, value_mul, value_scale, modulus_zero, zero_mul, Int.cast_ofNat,
    ← word_value] at h
  change _ = (value elevenSelmerGenerator rootCoeffs) ^ 2
  linear_combination -h

/-- The absolute norm of the actual nine-class product is strictly negative. -/
theorem kernelElement_absoluteNorm_neg : Algebra.norm ℚ (kernelElement : ElevenSelmerField) < 0 := by
  obtain ⟨w, hw⟩ := kernelElement_square
  have h := congrArg (Algebra.norm ℚ) hw
  have hc : Algebra.norm ℚ (-55 : ElevenSelmerField) = (-55 : ℚ) ^ 25 := by
    rw [show (-55 : ElevenSelmerField) = algebraMap ℚ ElevenSelmerField (-55) by norm_num,
      Algebra.norm_algebraMap, elevenSelmerField_finrank]
  rw [map_mul, hc, map_pow] at h
  by_contra! hn
  have hpos := lt_of_le_of_ne hn (Ne.symm (Algebra.norm_ne_zero_iff.mpr kernelElement.ne_zero))
  have hneg := mul_neg_of_neg_of_pos (by norm_num : (-55 : ℚ) ^ 25 < 0) hpos
  rw [h] at hneg
  exact (sq_nonneg _).not_gt hneg

/-- Its relative norm is therefore nonsquare in the real quintic field. -/
theorem kernelElement_relativeNorm_not_square :
    ¬ IsSquare (Algebra.norm ElevenRealField (kernelElement : ElevenSelmerField)) := by
  intro hs
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp hs
  have hn := congrArg (Algebra.norm ℚ) hw
  rw [Algebra.norm_norm, map_pow] at hn
  exact (hn ▸ sq_nonneg _).not_gt kernelElement_absoluteNorm_neg

end Proofs.Beal.ElevenKernelNorm
