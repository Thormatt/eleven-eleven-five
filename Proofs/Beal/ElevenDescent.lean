module

public import Proofs.Beal.ElevenFactor
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! # The integer descent for the signature (11,11,5)

The hypotheses below use the integer equation and the nested integer gcd of
the fixed-signature statements in the B9 draft. All bases may be negative.
-/

@[expose] public section

namespace Proofs.Beal

/-- Primitivity of the triple implies coprimality of the first two bases. -/
theorem coprime_eleven_inputs {a b c : ℤ}
    (hprim : Int.gcd (Int.gcd a b) c = 1) (heq : a ^ 11 + b ^ 11 = c ^ 5) :
    Int.gcd a b = 1 := by
  have hd : (Int.gcd a b : ℤ) ∣ c ^ 5 := by
    rw [← heq]
    exact dvd_add ((Int.gcd_dvd_left a b).trans (dvd_pow_self a (by decide : 11 ≠ 0)))
      ((Int.gcd_dvd_right a b).trans (dvd_pow_self b (by decide : 11 ≠ 0)))
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hprim
  have hu := hcop.pow_right.isUnit_of_dvd hd
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
    (show (Int.gcd a b : ℤ) ∣ ((1 : ℕ) : ℤ) from isUnit_iff_dvd_one.mp hu))

/-- Away from 11 the sum and its integer cyclotomic cofactor are coprime
fifth powers. Their signed fifth roots recover the original third base. -/
theorem eleven_fifth_descent {a b c : ℤ}
    (hprim : Int.gcd (Int.gcd a b) c = 1) (heq : a ^ 11 + b ^ 11 = c ^ 5)
    (h11 : ¬ (11 : ℤ) ∣ a + b) :
    ∃ u v : ℤ, a + b = u ^ 5 ∧ elevenCofactor a b = v ^ 5 ∧
      c = u * v ∧ IsCoprime u v := by
  have hcop := isCoprime_add_elevenCofactor (coprime_eleven_inputs hprim heq) h11
  have hprod := (add_mul_elevenCofactor a b).trans heq
  have hodd : Odd (5 : ℕ) := ⟨2, rfl⟩
  obtain ⟨⟨u, hu⟩, v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop hodd hprod
  refine ⟨u, v, hu, hv, hodd.pow_injective ?_, ?_⟩
  · simpa [hu, hv, mul_pow] using hprod.symm
  · rw [hu, hv] at hcop
    exact (hcop.of_isCoprime_of_dvd_left (dvd_pow_self u (by decide : 5 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self v (by decide : 5 ≠ 0))

/-- The conditions at 11 on the third base and on the sum are equivalent. -/
theorem eleven_dvd_iff_dvd_sum {a b c : ℤ} (heq : a ^ 11 + b ^ 11 = c ^ 5) :
    (11 : ℤ) ∣ c ↔ (11 : ℤ) ∣ a + b := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h : (a : ZMod 11) ^ 11 + (b : ZMod 11) ^ 11 = (c : ZMod 11) ^ 5 := by
    simpa using congrArg (fun n : ℤ ↦ (n : ZMod 11)) heq
  rw [ZMod.pow_card, ZMod.pow_card] at h
  change ((11 : ℕ) : ℤ) ∣ c ↔ ((11 : ℕ) : ℤ) ∣ a + b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd c 11,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 11, Int.cast_add, h]
  simp

end Proofs.Beal
