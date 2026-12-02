module

public import Proofs.Beal.ElevenCurve
public import Proofs.Beal.ElevenGlobalDescent
public import Proofs.Beal.ElevenGlobalUnits

/-! # Reduction of the primitive residual equation to its rational disk

The quadratic factor has a fifth root in the ring of integers of the real
quintic field. A primitive residual input therefore supplies both fifth
roots used by the disk parametrization.
-/

@[expose] public section

namespace Proofs.Beal

open NumberField

/-- Under the residual congruences the first quadratic factor is a fifth power. -/
theorem eleven_first_fifth_descent {a b c : ℤ} (hprim : Int.gcd (Int.gcd a b) c = 1)
    (heq : a ^ 11 + b ^ 11 = c ^ 5) (h11 : ¬ (11 : ℤ) ∣ a + b)
    (h10 : (10 : ℤ) ∣ a * b) :
    ∃ w : 𝓞 ElevenRealField,
      (a : 𝓞 ElevenRealField) ^ 2 + elevenRealTrace * a * b + (b : 𝓞 ElevenRealField) ^ 2 =
        w ^ 5 := by
  obtain ⟨ε, w, hw⟩ := eleven_first_unit_descent hprim heq h11
  obtain ⟨v, hv⟩ := eleven_reduced_unit_is_fifth hprim heq h11 h10 ε w hw
  obtain ⟨d, hd⟩ := ElevenGlobalUnits.is_fifth_power_of_reduction ε
    ⟨v, congrArg Units.val hv⟩
  exact ⟨(d : 𝓞 ElevenRealField) * w, by simpa only [hd, Units.val_pow_eq_pow_val, mul_pow] using hw⟩

/-- If the actual C3 disk contains only the central point in its rational
parameter, the residual divisibility conclusion follows for every primitive solution. -/
theorem eleven_residual_of_disk_points
    (disk : ∀ (x : ElevenRealField) (z : ℚ), ¬ 2 ∣ z.den →
      (2 - realTraceElement) * (2 * (z : ElevenRealField)) * (2 * (z : ElevenRealField) + 1) =
        x ^ 5 - 1 → z = 0)
    (a b c : ℤ) (h : a * b * c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a ^ 11 + b ^ 11 = c ^ 5)
    (h10 : (10 : ℤ) ∣ a * b) : (11 : ℤ) ∣ a + b := by
  by_contra h11
  obtain ⟨hn, hprim, heq⟩ := h
  obtain ⟨w, hw⟩ := eleven_first_fifth_descent hprim heq h11 h10
  have hwK := congrArg (algebraMap (𝓞 ElevenRealField) ElevenRealField) hw
  simp only [map_add, map_pow, map_mul, map_intCast] at hwK
  obtain ⟨u, _, hu, _, _, _⟩ := eleven_fifth_descent hprim heq h11
  have h₂ : (2 : ℤ) ∣ a * b := (by decide : (2 : ℤ) ∣ 10).trans h10
  have hab := Int.isCoprime_iff_gcd_eq_one.mpr (coprime_eleven_inputs hprim heq)
  have hodd : ¬ (2 : ℤ) ∣ a + b := by
    intro hs
    rcases Int.prime_two.dvd_mul.mp h₂ with ha | hb
    · exact Int.prime_two.not_isUnit (hab.isUnit_of_dvd' ha ((dvd_add_right ha).mp hs))
    · exact Int.prime_two.not_isUnit (hab.isUnit_of_dvd' ((dvd_add_left hb).mp hs) hb)
  have hzero := eleven_zero_of_disk_points hodd h₂ hu hwK disk
  exact hn (by rw [hzero, zero_mul])

end Proofs.Beal
