module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Lower bounds for the Gamma factors on the line with real part two -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilGammaBounds

open Complex Real
open scoped ComplexConjugate

private theorem sinh_bound (y : ℝ) : |Real.sinh y| ≤ |y| * Real.exp |y| := by
  rw [Real.abs_sinh, Real.sinh_eq]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*|y|)) (Real.exp_pos |y|).le
  rw [← Real.exp_add, show |y| + -2*|y| = -|y| by ring] at h
  linarith

/-- Reflection and the recurrence give the exact squared Gamma norm times a hyperbolic sine. -/
theorem gamma_one_norm_identity (t : ℝ) :
    ‖Complex.Gamma ((t : ℂ)*I + 1)‖^2 * |Real.sinh (π*t)| = π*|t| := by
  by_cases ht : t = 0
  · simp [ht]
  let z : ℂ := (t : ℂ) * I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero
  have hconj : 1-z = conj (z+1) := by simp [z]; ring
  have hs : Complex.sin (π*z) = (Real.sinh (π*t) : ℂ)*I := by
    rw [show (π : ℂ)*z = ((π*t : ℝ) : ℂ)*I by push_cast; ring, sin_mul_I, ofReal_sinh]
  have hs0 : Complex.sin (π*z) ≠ 0 := by
    rw [hs]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht))) I_ne_zero
  have href := (eq_div_iff hs0).mp (Complex.Gamma_mul_Gamma_one_sub z)
  have he : Complex.Gamma (z+1) * conj (Complex.Gamma (z+1)) * Complex.sin (π*z) = z*π := by
    rw [← Complex.Gamma_conj, ← hconj, Complex.Gamma_add_one z hz]
    linear_combination z * href
  have hn := congrArg norm he
  simp only [hs, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, z, abs_of_pos Real.pi_pos] at hn
  simpa only [sq, mul_comm π] using hn

/-- A positive exponential minorant for Γ(1+it), valid at every real height. -/
theorem gamma_one_lower (t : ℝ) :
    Real.exp (-(π*|t|)/2) ≤ ‖Complex.Gamma ((t : ℂ)*I+1)‖ := by
  by_cases ht : t = 0
  · simp [ht]
  have hp : 0 < π*|t| := mul_pos Real.pi_pos (abs_pos.mpr ht)
  have h := mul_le_mul_of_nonneg_left (sinh_bound (π*t))
    (sq_nonneg ‖Complex.Gamma ((t : ℂ)*I+1)‖)
  rw [gamma_one_norm_identity, abs_mul, abs_of_pos Real.pi_pos] at h
  have he : 1 ≤ ‖Complex.Gamma ((t : ℂ)*I+1)‖^2 * Real.exp (π*|t|) :=
    (mul_le_mul_iff_right₀ hp).mp (by simpa [mul_assoc, mul_comm, mul_left_comm] using h)
  have hsq : Real.exp (-(π*|t|)/2)^2 ≤ ‖Complex.Gamma ((t : ℂ)*I+1)‖^2 := by
    rw [sq, ← Real.exp_add, show -(π*|t|)/2 + -(π*|t|)/2 = -(π*|t|) by ring,
      Real.exp_neg, inv_eq_one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr he
  nlinarith [Real.exp_pos (-(π*|t|)/2), norm_nonneg (Complex.Gamma ((t : ℂ)*I+1))]

/-- Real and complex places contribute explicitly controlled exponential factors at 2+it. -/
theorem gammaReal_lower (t : ℝ) :
    π^(-1 : ℝ) * Real.exp (-(π*|t|)/4) ≤ ‖Gammaℝ ((t : ℂ)*I+2)‖ := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (-((t : ℂ)*I+2)/2).re = -1 by simp,
    show ((t : ℂ)*I+2)/2 = ((t/2 : ℝ) : ℂ)*I+1 by push_cast; ring]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos Real.pi_pos _).le
  convert gamma_one_lower (t/2) using 2
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem gammaComplex_lower (t : ℝ) :
    2*(2*π)^(-2 : ℝ) * Real.exp (-(π*|t|)/2) ≤ ‖Gammaℂ ((t : ℂ)*I+2)‖ := by
  have hp : 0 < 2*π := by positivity
  rw [Gammaℂ_def, norm_mul, norm_mul, show (2:ℂ)*(π:ℂ) = ((2*π : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hp, show (-((t : ℂ)*I+2)).re = -2 by simp, Complex.norm_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (gamma_one_lower t).trans ?_
  have h := Complex.norm_Gamma_le_norm_Gamma_add_of_one_le_re
    (s := (t : ℂ)*I+1) (by simp) 1
  simpa only [Nat.cast_one, add_assoc, one_add_one_eq_two] using h

end Proofs.Beal.ElevenWeilGammaBounds
