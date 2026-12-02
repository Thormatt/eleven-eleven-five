module

public import Proofs.Beal.ElevenDescent
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

/-! # Divisibility by 25 in the (11,11,5) descent -/

@[expose] public section

namespace Proofs.Beal

private theorem fifth_fixed_mod_twentyFive : ∀ x : ZMod 25, (x ^ 5) ^ 5 = x ^ 5 := by
  decide

/-- Among residues with both the sum and the sum of eleventh powers fixed by the
fifth-power map, divisibility of the product by five forces it to vanish modulo 25. -/
private theorem product_mod_twentyFive : ∀ x y : ZMod 25,
    5 * (x * y) = 0 → (x + y) ^ 5 = x + y →
    (x ^ 11 + y ^ 11) ^ 5 = x ^ 11 + y ^ 11 → x * y = 0 := by
  decide

/-- Once the integer descent gives a fifth-power sum, the residual condition
`5 ∣ a*b` strengthens to `25 ∣ a*b`. -/
theorem twentyFive_dvd_of_eleven_fifth {a b c u : ℤ}
    (heq : a ^ 11 + b ^ 11 = c ^ 5) (hs : a + b = u ^ 5)
    (h5 : (5 : ℤ) ∣ a * b) : (25 : ℤ) ∣ a * b := by
  have hs' : (a : ZMod 25) + b = (u : ZMod 25) ^ 5 := by
    simpa using congrArg (fun n : ℤ ↦ (n : ZMod 25)) hs
  have heq' : (a : ZMod 25) ^ 11 + (b : ZMod 25) ^ 11 = (c : ZMod 25) ^ 5 := by
    simpa using congrArg (fun n : ℤ ↦ (n : ZMod 25)) heq
  have hz : (5 : ZMod 25) * ((a : ZMod 25) * b) = 0 := by
    obtain ⟨k, hk⟩ := h5
    have h : (a : ZMod 25) * b = 5 * (k : ZMod 25) := by
      simpa using congrArg (fun n : ℤ ↦ (n : ZMod 25)) hk
    rw [h, ← mul_assoc, show (5 : ZMod 25) * 5 = 0 by decide, zero_mul]
  have hprod := product_mod_twentyFive (a : ZMod 25) (b : ZMod 25) hz
    (by rw [hs']; exact fifth_fixed_mod_twentyFive _)
    (by rw [heq']; exact fifth_fixed_mod_twentyFive _)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a*b) 25).mp (by simpa using hprod)

/-- For the primitive residual equation, one of the two bases is itself a
multiple of 25. The fifth-power representation of the sum comes from descent. -/
theorem twentyFive_dvd_base_of_eleven_residual {a b c : ℤ}
    (hprim : Int.gcd (Int.gcd a b) c = 1) (heq : a^11 + b^11 = c^5)
    (h11 : ¬ (11 : ℤ) ∣ a+b) (h10 : (10 : ℤ) ∣ a*b) :
    (25 : ℤ) ∣ a ∨ (25 : ℤ) ∣ b := by
  have h5 : (5 : ℤ) ∣ a*b := dvd_trans (by decide : (5 : ℤ) ∣ 10) h10
  obtain ⟨u, _, hu, _⟩ := eleven_fifth_descent hprim heq h11
  have h25 := twentyFive_dvd_of_eleven_fifth heq hu h5
  have hp : Prime (5 : ℤ) := by norm_num
  have hab := Int.isCoprime_iff_gcd_eq_one.mpr (coprime_eleven_inputs hprim heq)
  rcases hp.dvd_mul.mp h5 with ha | hb
  · have h : IsCoprime (5 : ℤ) b := hab.of_isCoprime_of_dvd_left ha
    have h' : IsCoprime (5^2 : ℤ) b := h.pow_left
    exact Or.inl (h'.dvd_of_dvd_mul_right h25)
  · have h : IsCoprime (5 : ℤ) a := hab.symm.of_isCoprime_of_dvd_left hb
    have h' : IsCoprime (5^2 : ℤ) a := h.pow_left
    exact Or.inr (h'.dvd_of_dvd_mul_left h25)

end Proofs.Beal
