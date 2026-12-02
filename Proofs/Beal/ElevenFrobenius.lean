module

public import Proofs.Beal.ElevenUnits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

/-! # Fifth powers in the local unit sieve

The fifth iterate of Frobenius fixes the integral trace modulo 5, since
5⁵ is 1 modulo 11. Lifting this congruence to the ring modulo 25 shows
that the character with exponent 3124 kills all invertible fifth powers.
-/

@[expose] public section

namespace Proofs.Beal.ElevenUnits

private theorem five_dvd_frobenius_sub (x : ResidueRing) : (5 : ResidueRing) ∣ x^3125 - x := by
  classical
  let I : Ideal ResidueRing := Ideal.span {5}
  let Q := ResidueRing ⧸ I
  let q : ResidueRing →+* Q := Ideal.Quotient.mk I
  suffices hx : q (x^3125-x) = 0 from
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hx)
  cases subsingleton_or_nontrivial Q with
  | inl hs => exact Subsingleton.elim _ _
  | inr hs =>
    let _ : Nontrivial Q := hs
    have hq5 : (5 : Q) = 0 := by
      have h : q 5 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      simpa only [map_ofNat] using h
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : CharP Q 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr hq5
    let F := iterateFrobenius Q 5 5
    have hz : F (q residueZeta) = q residueZeta := by
      change (q residueZeta)^(5^5) = _
      rw [show (5:ℕ)^5 = 11*284+1 by decide, pow_succ, pow_mul, ← map_pow,
        residueZeta_pow_eleven, map_one, one_pow, one_mul]
    have hhom : F.comp q = q := by
      apply AdjoinRoot.ringHom_ext
      · ext a
        rw [← ZMod.natCast_zmod_val a]
        simp only [map_natCast]
      · change F (q residueTrace) = q residueTrace
        rw [← residueZeta_trace, map_add, map_pow, map_add, map_pow, hz]
    have hf := DFunLike.congr_fun hhom x
    change (q x)^3125 = q x at hf
    rw [map_sub, map_pow, hf, sub_self]

theorem residue_fifth_fixed (x : ResidueRing) : x^15625 = x^5 := by
  obtain ⟨k, hk⟩ := five_dvd_frobenius_sub x
  have heq : x^3125 = x + 5*k := by linear_combination hk
  have h25 : (25 : ResidueRing) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 25) ResidueRing) (show (25 : ZMod 25) = 0 by decide)
  calc
    x^15625 = (x^3125)^5 := pow_mul x 3125 5
    _ = (x + 5*k)^5 := by rw [heq]
    _ = x^5 + 25*(x^4*k + 10*x^3*k^2 + 50*x^2*k^3 + 125*x*k^4 + 125*k^5) := by ring
    _ = x^5 := by rw [h25]; ring

theorem residue_fifth_character (w : ResidueRingˣ) :
    ((w : ResidueRing)^5)^3124 = 1 := by
  have h : w^15625 = w^5 := Units.ext (by simpa using residue_fifth_fixed (w : ResidueRing))
  have h' : (w^5)^3124 * w^5 = 1 * w^5 := by
    simpa only [← pow_mul, ← pow_add, one_mul] using h
  exact congrArg Units.val (mul_right_cancel h')

end Proofs.Beal.ElevenUnits
