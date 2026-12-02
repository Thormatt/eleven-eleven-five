module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

/-! # Finite dyadic obstructions for the degree-25 descent

The 27 by 22 matrix is `SEL_RB` in the frozen B11 impl-y archive. Its columns
use the generator order of B35. The two target vectors are the local classes
printed for W = 2 (direct) and W = 4 (after halving) in `c1_64.out` and
`c1_128.out`. A binary literal stores coordinate zero in the least significant bit.
These results concern the stated matrix. Its interpretation as localization
on the number field requires the arithmetic identifications.
-/

@[expose] public section

namespace Proofs.Beal.ElevenDyadicMatrix

open Matrix
open scoped BigOperators

def bits {n : ℕ} (m : ℕ) (i : Fin n) : ZMod 2 :=
  if m.testBit i.val then 1 else 0

def matrixRows : Vector ℕ 27 := #v[
    0b0000001000000000000000,
    0b1110100101110010000000,
    0b0110100110100100000000,
    0b0100000001100100000000,
    0b1101010110001101100000,
    0b1110000000011001000000,
    0b1100110000001111000000,
    0b1010010100101011000000,
    0b0110000111001101000000,
    0b1110010111001111000000,
    0b1010000011001111000000,
    0b0000000111000100010101,
    0b1110010100000110110100,
    0b0000111011001000110010,
    0b0010010010011100001100,
    0b0000111101111110001110,
    0b0110110111011100100000,
    0b1011010111111110100000,
    0b1010110001101100000000,
    0b1100110010101101100000,
    0b1100000000001101100000,
    0b0100010111011100000000,
    0b1000100011010001100000,
    0b1011000100100111100000,
    0b0000110001011110100000,
    0b0001100110011100000000,
    0b1000110110110101000101]

/-- The archived dyadic matrix, with one column per B35 generator. -/
def localization : Matrix (Fin 27) (Fin 22) (ZMod 2) := fun i ↦ bits matrixRows[i]

/-- The direct disk class at W = 2, in the coordinates of impl-y. -/
def targetA : Fin 27 → ZMod 2 := bits 0b010011001010000000000000000

/-- The class of the half at W = 4 in the same coordinates. -/
def targetB : Fin 27 → ZMod 2 := bits 0b000010001010000000000000000

/-- The parity of one-based coordinates 5, 9, 11, 17, 18, and 20. -/
def separator : Fin 27 → ZMod 2 := bits 0b000000010110000010100010000

/-- The sole nonzero kernel vector, supported at one-based columns
5, 9, 10, 17, 18, 19, 20, 21, and 22. -/
def kernelWord : Fin 22 → ZMod 2 := bits 0b1111110000001100010000

/-- The row of signs of the absolute norms of the scaled B35 generators.
Here a negative norm is encoded by one. -/
def normSign : Fin 22 → ZMod 2 := bits 0b0010000110001011111101

private theorem separator_rows : separator ᵥ* localization = 0 := by
  funext j
  exact (by decide +kernel : ∀ j, ∑ i, separator i * localization i j = 0) j

theorem separator_localization (e : Fin 22 → ZMod 2) :
    separator ⬝ᵥ (localization *ᵥ e) = 0 := by
  rw [dotProduct_mulVec, separator_rows, zero_dotProduct]

theorem separator_targetA : separator ⬝ᵥ targetA = 1 := by decide +kernel

theorem separator_targetB : separator ⬝ᵥ targetB = 1 := by decide +kernel

theorem targets_excluded (e : Fin 22 → ZMod 2) :
    localization *ᵥ e ≠ targetA ∧ localization *ᵥ e ≠ targetB := by
  have h := separator_localization e
  constructor
  · intro he
    rw [he, separator_targetA] at h
    exact one_ne_zero h
  · intro he
    rw [he, separator_targetB] at h
    exact one_ne_zero h

theorem kernelWord_localization : localization *ᵥ kernelWord = 0 := by
  funext i
  exact (by decide +kernel : ∀ i, ∑ j, localization i j * kernelWord j = 0) i

theorem kernelWord_normSign : normSign ⬝ᵥ kernelWord = 1 := by decide +kernel

/-- The first 21 rows below are independent dyadic coordinates. Appending
the norm-sign row gives an invertible 22 by 22 matrix. -/
private def selectedIndex : Vector (Fin 27) 22 := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 26, 0]

private def augmented : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  fun i j ↦ if i = 21 then normSign j else localization selectedIndex[i] j

private def inverseRows : Vector ℕ 22 := #v[
    0b0110100111100110100110,
    0b0000110110001010110001,
    0b0000100111101010000100,
    0b0011001101100001001110,
    0b1101010101100111110000,
    0b0000101000000100101000,
    0b0110011111011111111010,
    0b0111100111011011101010,
    0b1001110101111111110110,
    0b1110000010101100000010,
    0b0000110000000001010000,
    0b0111010111010001010110,
    0b0101000111011000101100,
    0b0000000000000011000100,
    0b0111100111011111001100,
    0b0000000000000000000001,
    0b1100000010100000000100,
    0b1010001101111110000110,
    0b1010100101111100011100,
    0b1000101101111010101110,
    0b1011100101110110000100,
    0b1011100101111110100010]

private def leftInverse : Matrix (Fin 22) (Fin 22) (ZMod 2) := fun i ↦ bits inverseRows[i]

set_option maxRecDepth 10000 in
private theorem inverse_entries : ∀ i j, (∑ k, leftInverse i k * augmented k j) =
    (if i = j then 1 else 0) := by decide +kernel

private theorem inverse_mul : leftInverse * augmented = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.one_apply] using inverse_entries i j

theorem kernel_trivial_of_normSign (e : Fin 22 → ZMod 2)
    (h : localization *ᵥ e = 0) (hs : normSign ⬝ᵥ e = 0) : e = 0 := by
  have ha : augmented *ᵥ e = 0 := by
    funext i
    by_cases hi : i = 21
    · simpa only [Matrix.mulVec, augmented, hi, ite_true, Pi.zero_apply] using hs
    · simpa only [Matrix.mulVec, augmented, hi, ite_false, Pi.zero_apply] using
        congrFun h selectedIndex[i]
  have he := congrArg (leftInverse.mulVec ·) ha
  simpa only [Matrix.mulVec_mulVec, inverse_mul, Matrix.one_mulVec, Matrix.mulVec_zero] using he

/-- The kernel consists of the identity word and the displayed nine-generator product. -/
theorem localization_zero_iff (e : Fin 22 → ZMod 2) :
    localization *ᵥ e = 0 ↔ e = 0 ∨ e = kernelWord := by
  constructor
  · intro h
    rcases (by decide +kernel : ∀ x : ZMod 2, x = 0 ∨ x = 1) (normSign ⬝ᵥ e) with hs | hs
    · exact Or.inl (kernel_trivial_of_normSign e h hs)
    · right
      apply sub_eq_zero.mp
      apply kernel_trivial_of_normSign
      · rw [Matrix.mulVec_sub, h, kernelWord_localization, sub_self]
      · rw [dotProduct_sub, hs, kernelWord_normSign, sub_self]
  · rintro (rfl | rfl)
    · exact Matrix.mulVec_zero _
    · exact kernelWord_localization

end Proofs.Beal.ElevenDyadicMatrix
