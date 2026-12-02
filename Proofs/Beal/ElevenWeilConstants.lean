module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rational constants in the explicit-formula inequality at B = 62/5 -/

@[expose] public section

open Real

namespace Proofs.Beal.ElevenWeilConstants

/-- The 255th lower approximation uses only the finite harmonic sum and log(2). -/
private theorem gamma_lower : (0.57526 : ℝ) ≤ eulerMascheroniConstant := by
  have hh : (61204387 / 10000000 : ℚ) ≤ harmonic 255 := by decide +kernel
  have hh' : (61204387 / 10000000 : ℝ) ≤ (harmonic 255 : ℚ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
  have h := eulerMascheroniSeq_lt_eulerMascheroniConstant 255
  change (harmonic 255 : ℚ) - log (255 + 1 : ℝ) < eulerMascheroniConstant at h
  rw [show 255 + 1 = (2 : ℝ)^8 by norm_num, Real.log_pow] at h
  calc
    _ ≤ (61204387 / 10000000 : ℝ) - 8*0.6931471808 := by norm_num
    _ ≤ (harmonic 255 : ℚ) - 8*log 2 :=
      sub_le_sub hh' (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num))
    _ ≤ _ := by simpa only [Nat.cast_ofNat] using h.le

/-- Compare 4π with 25/2, and bound the small logarithmic remainder by 1−1/x. -/
private theorem log_four_pi_lower : (2.53098 : ℝ) ≤ log (4*π) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (4*3.1415)/(5^2/2)) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_pow] at h
  have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 4*3.1415)
    (mul_le_mul_of_nonneg_left Real.pi_gt_d4.le (by norm_num : (0 : ℝ) ≤ 4))
  linarith only [h, hm, Real.log_two_lt_d9, Real.log_five_gt_d9]

/-- Archimedean lower expression with the two exponential-moment majorants. -/
theorem archimedean_lower :
    (81.343 : ℝ) ≤ 25*(eulerMascheroniConstant + log (4*π)) + 5 -
      π^2/(6*(62/5)^2) * (5*(31/9) + 25*(14243/3375)) := by
  have hpi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  calc
    _ ≤ 25*((0.57526 : ℝ) + 2.53098) + 5 -
        3.1416^2/(6*(62/5)^2) * (5*(31/9) + 25*(14243/3375)) := by norm_num
    _ ≤ _ := by
      apply sub_le_sub
      · exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add gamma_lower log_four_pi_lower)
          (by norm_num : (0 : ℝ) ≤ 25)) 5
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpi (by norm_num)) (by norm_num)

/-- The ratio 11·2⁹/(3²·5⁴) is 5632/5625, close enough to one to bound
its logarithm above by subtracting one. -/
private theorem log_eleven_upper : log 11 ≤ (2.397897 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (x := (11*2^9)/(3^2*5^4)) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h
  linarith only [h, Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

/-- Upper bound on the logarithm of the integer discriminant certificate. -/
theorem discriminant_log_upper : log ((2 : ℝ)^20 * 5^25 * 11^20) ≤ 102.057 := by
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow]
  linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9, log_eleven_upper]

end Proofs.Beal.ElevenWeilConstants
