module

public import Proofs.Beal.ElevenClassNumber
public import Proofs.Beal.ElevenAtFive
public import Proofs.Beal.ElevenReductionMap
public import Proofs.Beal.ElevenIdealFactors

/-!
# Global unit factors for a primitive solution of a¹¹ + b¹¹ = c⁵

The integer descent supplies a fifth power for the product, and class number one
in the real quintic field makes the fifth root ideal of each factor principal.
-/

@[expose] public section

namespace Proofs.Beal

open NumberField
local notation "O" => 𝓞 ElevenRealField

/-- Each of the five quadratic factors is a unit times a fifth power in the actual
ring of integers of the real eleventh cyclotomic subfield. -/
theorem elevenGlobal_unit_descent {a b c : ℤ} (hprim : Int.gcd (Int.gcd a b) c = 1)
    (heq : a^11 + b^11 = c^5) (h11 : ¬ (11 : ℤ) ∣ a+b) (i : Fin 5) :
    ∃ ε : Oˣ, ∃ w : O, elevenQuadratic elevenRealTrace (a : O) b i = (ε : O)*w^5 := by
  let : IsPrincipalIdealRing O := NumberField.classNumber_eq_one_iff.mp elevenRealField_classNumber
  have hab : IsCoprime (a : O) (b : O) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (coprime_eleven_inputs hprim heq)).intCast
  have hp : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)
  have hc : IsCoprime c (11 : ℤ) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => h11 ((eleven_dvd_iff_dvd_sum heq).mp h))).symm
  have hc' : IsCoprime (c : O) (11 : O) := by simpa using hc.intCast (R := O)
  obtain ⟨_, v, _, hv, _, _⟩ := eleven_fifth_descent hprim heq h11
  have hs : (a : O) + b ≠ 0 := by
    exact_mod_cast (show a+b ≠ 0 from fun h => h11 (h ▸ dvd_zero _))
  have hprod : a^11 + b^11 = (a+b)*v^5 := by rw [← hv, add_mul_elevenCofactor]
  have hprod' : (a : O)^11 + (b : O)^11 = (a+b : O)*(v : O)^5 := by exact_mod_cast hprod
  have hart := eleven_sum_eq_conjugate_product elevenRealTrace_eq_zero (a : O) (b : O)
  exact elevenQuadratic_unit_mul_fifth elevenRealTrace_eq_zero hab hc' (by exact_mod_cast heq)
    (mul_left_cancel₀ hs (hart.symm.trans hprod')) i

/-- The first factor, with its coefficients ordered as in the residual curve equation. -/
theorem eleven_first_unit_descent {a b c : ℤ} (hprim : Int.gcd (Int.gcd a b) c = 1)
    (heq : a^11 + b^11 = c^5) (h11 : ¬ (11 : ℤ) ∣ a+b) :
    ∃ ε : Oˣ, ∃ w : O, (a : O)^2 + elevenRealTrace*a*b + (b : O)^2 = (ε : O)*w^5 := by
  simpa [elevenQuadratic, elevenTraceAt, add_assoc, add_comm, add_left_comm, mul_assoc] using
    elevenGlobal_unit_descent hprim heq h11 (0 : Fin 5)

open ElevenUnits

private theorem unit_isFifth_of_unit_mul_fifth {R : Type*} [CommRing R] {s w : R} (ε : Rˣ)
    (hs : IsUnit s) (h : s^10 = (ε : R) * w^5) :
    ∃ z : Rˣ, ε = z^5 := by
  have hleft : IsUnit ((ε : R) * w^5) := h ▸ hs.pow 10
  have hw : IsUnit w := (isUnit_pow_iff (by decide : 5 ≠ 0)).mp (IsUnit.mul_iff.mp hleft).2
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨v, rfl⟩ := hw
  refine ⟨u^2 / v, ?_⟩
  rw [div_pow, eq_div_iff_mul_eq']
  apply Units.ext
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, ← pow_mul] using h.symm

private theorem sum_coprime_five {a b : ℤ} (hab : IsCoprime a b) (h5 : (5:ℤ) ∣ a*b) : IsCoprime (a+b) (5:ℤ) := by
  have hp : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hsum
  rcases hp.dvd_mul.mp h5 with ha | hb
  · exact hp.not_isUnit (hab.isUnit_of_dvd' ha ((dvd_add_right ha).mp hsum))
  · exact hp.not_isUnit (hab.isUnit_of_dvd' ((dvd_add_left hb).mp hsum) hb)

/-- In the residual case the first global unit becomes a fifth power in the
residue unit group. Here the integral bases and their fifth roots retain their signs. -/
theorem eleven_reduced_unit_is_fifth {a b c : ℤ} (hprim : Int.gcd (Int.gcd a b) c = 1)
    (heq : a^11 + b^11 = c^5) (h11 : ¬ (11 : ℤ) ∣ a+b) (h10 : (10 : ℤ) ∣ a*b)
    (ε : (𝓞 ElevenRealField)ˣ) (w : 𝓞 ElevenRealField)
    (hw : (a : 𝓞 ElevenRealField)^2 + elevenRealTrace*a*b + (b : 𝓞 ElevenRealField)^2 = (ε : 𝓞 ElevenRealField)*w^5) :
    ∃ v : ResidueRingˣ, Units.map elevenReduction.toMonoidHom ε = v^5 := by
  have h25 : (25 : ResidueRing) = 0 := by
    have h := congrArg (algebraMap (ZMod 25) ResidueRing) (show (25 : ZMod 25) = 0 by decide)
    simpa only [map_ofNat,map_zero] using h
  obtain ⟨k, hk⟩ : (25 : ℤ) ∣ a*b :=
    (show (25 : ℤ) ∣ a*b from (twentyFive_dvd_base_of_eleven_residual hprim heq h11 h10).elim
      (fun ha => dvd_mul_of_dvd_left ha _) (fun hb => dvd_mul_of_dvd_right hb _))
  have habz : (a : ResidueRing)*b = 0 := by
    have h := congrArg (fun n : ℤ => (n : ResidueRing)) hk
    simpa only [Int.cast_mul, Int.cast_ofNat, h25, zero_mul] using h
  have h5 : (5 : ℤ) ∣ a*b := (by decide : (5:ℤ) ∣ 10).trans h10
  have hcop := (sum_coprime_five (Int.isCoprime_iff_gcd_eq_one.mpr (coprime_eleven_inputs hprim heq)) h5).pow_right (n := 2)
  have hcop2 : IsCoprime (a+b) (25:ℤ) := by simpa only [show (5:ℤ)^2=25 by decide] using hcop
  have hs : IsUnit ((a+b : ℤ) : ResidueRing) := by
    have hs := hcop2.intCast (R := ResidueRing)
    simpa only [Int.cast_ofNat, h25, isCoprime_zero_right] using hs
  obtain ⟨u,_,hu,_,_,_⟩ := eleven_fifth_descent hprim heq h11
  rw [hu,Int.cast_pow] at hs
  have hu' : (a : ResidueRing) + b = (u : ResidueRing)^5 := by
    simpa only [Int.cast_add, Int.cast_pow] using congrArg (fun n : ℤ => (n : ResidueRing)) hu
  have hh := congrArg elevenReduction hw
  simp only [map_add, map_pow, map_mul, map_intCast, elevenReduction_trace] at hh
  apply unit_isFifth_of_unit_mul_fifth (s := (u : ResidueRing)) (w := elevenReduction w) _ ((isUnit_pow_iff (by decide : 5 ≠ 0)).mp hs)
  change (u : ResidueRing)^10 = elevenReduction (ε : O) * (elevenReduction w)^5
  rw [←hh, show (u:ResidueRing)^10=((u:ResidueRing)^5)^2 by ring, ←hu']
  linear_combination (2 - residueTrace) * habz
end Proofs.Beal
