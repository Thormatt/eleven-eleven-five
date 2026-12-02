module

public import Proofs.Beal.ElevenClassWitness
public import Proofs.Beal.ElevenDenseWitness

/-! # Integral witnesses from denominator-cleared polynomial certificates -/

@[expose] public section

namespace Proofs.Beal.ElevenArchiveNorm

open Polynomial NumberField ElevenClassWitness
open scoped NumberField

local notation "L" => ElevenSelmerField
local notation "O" => 𝓞 ElevenSelmerField
local notation "b" => elevenSelmerGenerator

/-- The numerator has ascending coefficients in b, already transported from the archive's x = −b. -/
def clears (d : ℤ) (i : ℕ) : List ℤ → Bool
  | [] => true
  | c :: cs => decide (d ∣ c * 2^(i/5)) && clears d (i+1) cs

noncomputable def integralWitness (d : ℤ) (i : ℕ) : List ℤ → O
  | [] => 0
  | c :: cs =>
    ((c * 2^(i/5) / d : ℤ) : O) * elevenSelmerIntegral^(i%5) * (-archiveFifthHalf)^(i/5) +
      integralWitness d (i+1) cs

private theorem term_eq (d c : ℤ) (i : ℕ) (h : d ∣ c * 2^(i/5)) :
    (d : L) * (((c * 2^(i/5) / d : ℤ) : L) * b^(i%5) * (-(archiveFifthHalf : L))^(i/5)) =
      (c : L)*b^i := by
  have he : d * (c * 2^(i/5) / d) = c * 2^(i/5) :=
    (mul_comm _ _).trans (Int.ediv_mul_cancel h)
  have hL : (d : L) * ((c * 2^(i/5) / d : ℤ) : L) = (c : L) * (2 : L)^(i/5) := by
    exact_mod_cast he
  have hb : -(archiveFifthHalf : L) = b^5/2 := by rw [archiveFifthHalf_val]; ring
  rw [hb, div_pow, ← pow_mul, ← mul_assoc, ← mul_assoc, hL]
  have hi : i % 5 + 5*(i/5) = i := Nat.mod_add_div _ _
  conv_rhs => rw [← hi, pow_add]
  field_simp

theorem integralWitness_eval (d : ℤ) (i : ℕ) (cs : List ℤ) (h : clears d i cs = true) :
    (d : L) * (integralWitness d i cs : L) =
      b^i * aeval b (ofCoeffList (cs.map (Int.castRingHom ℚ))) := by
  induction cs generalizing i with
  | nil => simp [integralWitness]
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
    change (d : L) * (algebraMap O L (_ + _)) = _
    simp only [map_add, map_mul, map_intCast, map_pow, map_neg, mul_add, List.map_cons,
      ofCoeffList_cons, aeval_X, Int.coe_castRingHom]
    change (d : L) * (((c * 2^(i/5) / d : ℤ) : L) * b^(i%5) * (-(archiveFifthHalf : L))^(i/5)) +
      (d : L) * (integralWitness d (i+1) cs : L) = _
    rw [term_eq d c i (of_decide_eq_true hc), ih _ hs, pow_succ]
    simp only [Int.coe_castRingHom]
    ring

theorem integralWitness_cleared (d : ℤ) (cs : List ℤ) (h : clears d 0 cs = true) :
    aeval elevenSelmerIntegral (ofCoeffList cs) = (d : O) * integralWitness d 0 cs := by
  apply IsFractionRing.injective O L
  rw [map_mul, map_intCast]
  change _ = (d : L) * (integralWitness d 0 cs : L)
  rw [integralWitness_eval d 0 cs h, pow_zero, one_mul]
  rw [← map_ofCoeffList]
  exact Polynomial.map_aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (ψ := algebraMap O L)
    (Subsingleton.elim _ _) _ _

/-- The ascending coefficient list used in the numerical certificate presents the actual minimal polynomial. -/
theorem minpolyCoeffs_eq :
    ofCoeffList ElevenDenseWitness.minpolyCoeffs = elevenIntegralPolynomial := by
  norm_num [ElevenDenseWitness.minpolyCoeffs, ofCoeffList_cons, elevenIntegralPolynomial]
  ring

theorem minpolyCoeffs_aeval :
    aeval elevenSelmerIntegral (ofCoeffList ElevenDenseWitness.minpolyCoeffs) = 0 := by
  apply IsFractionRing.injective O L
  rw [map_zero, Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℤ)
    (ψ := algebraMap O L) (Subsingleton.elim _ _), Polynomial.map_id, minpolyCoeffs_eq]
  change aeval b elevenIntegralPolynomial = 0
  rw [← elevenSelmerGenerator_minpoly_int]
  exact minpoly.aeval _ _

theorem norm_integralWitness (d n : ℤ) (cs : List ℤ) (hd : d ≠ 0)
    (hc : clears d 0 cs = true)
    (hr : resultant (ofCoeffList ElevenDenseWitness.minpolyCoeffs) (ofCoeffList cs) = d^25 * n) :
    Algebra.norm ℤ (integralWitness d 0 cs) = n := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have hF : (ofCoeffList ElevenDenseWitness.minpolyCoeffs).map φ = elevenAbsolutePolynomial := by
    rw [minpolyCoeffs_eq]
    simp [elevenAbsolutePolynomial, elevenIntegralPolynomial]
  have hq := congrArg φ hr
  rw [← resultant_map_map, ← natDegree_map_eq_of_injective hφ,
    ← natDegree_map_eq_of_injective hφ, hF, map_ofCoeffList] at hq
  change _ = φ (d^25*n) at hq
  rw [map_mul, map_pow, ← norm_aeval] at hq
  have hcleared := integralWitness_eval d 0 cs hc
  rw [pow_zero, one_mul] at hcleared
  rw [← hcleared, map_mul] at hq
  have hdNorm : Algebra.norm ℚ (d : L) = (d : ℚ)^25 := by
    simpa only [map_intCast, elevenSelmerField_finrank] using
      Algebra.norm_algebraMap (R := ℚ) (S := L) (d : ℚ)
  rw [hdNorm, ← Algebra.coe_norm_int] at hq
  exact hφ (mul_left_cancel₀ (pow_ne_zero 25 (Int.cast_ne_zero.mpr hd : (d : ℚ) ≠ 0)) hq)

theorem absNorm_integralWitness (d n : ℤ) (cs : List ℤ) (hd : d ≠ 0)
    (hc : clears d 0 cs = true)
    (hr : resultant (ofCoeffList ElevenDenseWitness.minpolyCoeffs) (ofCoeffList cs) = d^25 * n) :
    (Ideal.span {integralWitness d 0 cs}).absNorm = n.natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_integralWitness d n cs hd hc hr]

/-- Archive line 2 has denominator 16 and is an integral element of signed norm 243. -/
theorem norm_dense_three : Algebra.norm ℤ (integralWitness 16 0 ElevenDenseWitness.numeratorCoeffs) = 243 := by
  apply norm_integralWitness 16 243 _ (by decide) (by decide +kernel)
  rw [ElevenDenseWitness.resultant_eq]
  norm_num

theorem absNorm_dense_three : (Ideal.span {integralWitness 16 0 ElevenDenseWitness.numeratorCoeffs}).absNorm = 243 := by
  rw [Ideal.absNorm_span_singleton, norm_dense_three]
  decide

end Proofs.Beal.ElevenArchiveNorm
