module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Proofs.Beal.ElevenCharacterPolynomials
public import Mathlib.Data.Matrix.Mul

/-! # The 22 quadratic-character rows for the degree-25 descent field

The integral coefficients are in ascending powers of the absolute generator. Column zero
is the least significant bit of each binary matrix row. Polynomial specialization and the
inverse matrix product are checked by kernel reduction.
-/

@[expose] public section

namespace Proofs.Beal.ElevenCharacterTable

open Polynomial Matrix
open scoped BigOperators

/-- The auxiliary residue characteristics, with one entry for each selected root. -/
def rowPrime (i : Fin 22) : ℕ :=
  (#v[23, 23, 23, 23, 23, 43, 43, 43, 43, 43, 67, 67, 67, 67, 67, 89, 89, 89, 89, 109, 109, 131] : Vector ℕ 22)[i]

/-- The selected residue of the absolute generator. -/
def rowRoot (i : Fin 22) : ZMod (rowPrime i) :=
  ((#v[4, 9, 10, 20, 21, 7, 21, 27, 28, 30, 13, 17, 27, 32, 45, 42, 58, 62, 84, 49, 66, 27] : Vector ℕ 22)[i] : ℕ)

/-- Binary character rows, with column zero in the least significant bit. -/
def rowBits : Vector ℕ 22 := #v[
  0b0111101001110001110111,
  0b0111001011010100111111,
  0b0001010101111010000001,
  0b1000100101001001000101,
  0b1010100001001010110001,
  0b0111110001110101001111,
  0b1000101011011100001001,
  0b1000100011110011001011,
  0b1100010100001111110011,
  0b0010110100001001100011,
  0b0000000000001111010011,
  0b0111101011110100001001,
  0b1101100111011001001011,
  0b0100000111101100101111,
  0b0000010100110001000011,
  0b1101000000010001010000,
  0b1010001011010111011010,
  0b0011111101100000100110,
  0b0001100000110001001000,
  0b1100110110100000010010,
  0b0101110010000000011110,
  0b0110111000011010100101]

private def inverseBits : Vector ℕ 22 := #v[
  0b0111110111110111011100,
  0b0000101011101010010000,
  0b0011011111011011000100,
  0b0010010101111011001101,
  0b1000010001010111010001,
  0b0011101001011101001011,
  0b1101011000011010101011,
  0b1011000001111101000001,
  0b0110011110010101101111,
  0b1111001010101000011000,
  0b0100001001011011000001,
  0b1110100000100010111101,
  0b1011110100000100001101,
  0b0001011111101111000110,
  0b1110011100001011110010,
  0b0001000110010001110000,
  0b1110110101110101101001,
  0b0110101100111001110001,
  0b0010001000100001101011,
  0b0000100010111101011110,
  0b0110111110011111111101,
  0b0101111110101000101101]

def bitMatrix (v : Vector ℕ 22) (i j : Fin 22) : ZMod 2 :=
  if v[i].testBit j.val then 1 else 0

/-- Matrix of quadratic-character bits for the 22 prime/root pairs and representatives. -/
def characterMatrix : Matrix (Fin 22) (Fin 22) (ZMod 2) := bitMatrix rowBits

private def leftInverse : Matrix (Fin 22) (Fin 22) (ZMod 2) := bitMatrix inverseBits

theorem row_prime : ∀ i, (rowPrime i).Prime := by decide +kernel

theorem row_good : ∀ i, (14080 : ZMod (rowPrime i)) ≠ 0 := by decide +kernel

theorem row_root : ∀ i, (rowRoot i)^25 + 6*(rowRoot i)^20 - 12*(rowRoot i)^15 -
    32*(rowRoot i)^10 + 16*(rowRoot i)^5 + 32 = 0 := by decide +kernel

private def horner {p : ℕ} (r : ZMod p) : List ℤ → ZMod p
  | [] => 0
  | a :: cs => a + r * horner r cs

private theorem aeval_horner {p : ℕ} (r : ZMod p) (cs : List ℤ) :
    aeval r (polynomialFromCoefficients cs) = horner r cs := by
  induction cs with
  | nil => simp [polynomialFromCoefficients, horner]
  | cons a cs ih => simp [polynomialFromCoefficients, horner, ih]

set_option maxRecDepth 10000 in
private theorem euler_values : ∀ i j, horner (rowRoot i) characterCoefficients[j] ≠ 0 ∧
    (horner (rowRoot i) characterCoefficients[j]) ^ (rowPrime i / 2) =
      (-1 : ZMod (rowPrime i)) ^ (characterMatrix i j).val := by decide +kernel

/-- All 484 specializations are nonzero and have their recorded Euler character. -/
theorem character_values (i j : Fin 22) : aeval (rowRoot i) (characterPolynomial j) ≠ 0 ∧
    (aeval (rowRoot i) (characterPolynomial j)) ^ (rowPrime i / 2) =
      (-1 : ZMod (rowPrime i)) ^ (characterMatrix i j).val := by
  simpa only [characterPolynomial, aeval_horner] using euler_values i j

set_option maxRecDepth 10000 in
private theorem inverse_entries : ∀ i j, (∑ k, leftInverse i k * characterMatrix k j) =
    (if i = j then 1 else 0) := by decide +kernel

private theorem inverse_mul : leftInverse * characterMatrix = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.one_apply] using inverse_entries i j

/-- The 22 by 22 matrix of character bits has trivial kernel over `ZMod 2`. -/
theorem matrix_kernel (e : Fin 22 → ZMod 2) (h : characterMatrix *ᵥ e = 0) : e = 0 := by
  have he := congrArg (leftInverse *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec, inverse_mul, Matrix.one_mulVec, Matrix.mulVec_zero] using he

private theorem row_neg_one : ∀ i, (-1 : ZMod (rowPrime i)) ≠ 1 := by decide +kernel

/-- If the specialization of a binary product is a square at every selected prime/root pair,
all its exponents vanish. -/
theorem characters_detect (e : Fin 22 → ZMod 2)
    (h : ∀ i, IsSquare (∏ j, aeval (rowRoot i) (characterPolynomial j) ^ (e j).val)) : e = 0 := by
  apply matrix_kernel
  funext i
  let _ : Fact (rowPrime i).Prime := ⟨row_prime i⟩
  have hn : (∏ j, aeval (rowRoot i) (characterPolynomial j) ^ (e j).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (character_values i j).1
  have he := (ZMod.euler_criterion (rowPrime i) hn).mp (h i)
  let N := ∑ j, (characterMatrix i j).val * (e j).val
  have hsign : (-1 : ZMod (rowPrime i)) ^ N = 1 := by
    calc
      (-1 : ZMod (rowPrime i)) ^ N = ∏ j, (-1 : ZMod (rowPrime i)) ^
          ((characterMatrix i j).val * (e j).val) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ = (∏ j, aeval (rowRoot i) (characterPolynomial j) ^ (e j).val) ^ (rowPrime i / 2) := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j _
        rw [pow_mul, ← (character_values i j).2, pow_right_comm]
      _ = 1 := he
  have hcast : (N : ZMod 2) = 0 := (neg_one_pow_eq_one_iff_even (row_neg_one i)).mp hsign |>.natCast_zmod_two
  change (∑ j, characterMatrix i j * e j) = 0
  simpa only [N, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast

end Proofs.Beal.ElevenCharacterTable
