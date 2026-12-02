module

public import Proofs.Beal.ElevenWeilKernel
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prime-power weight of the B15 test -/

@[expose] public section

open Real MeasureTheory
open Proofs.Beal.ElevenWeilAutocorrelation Proofs.Beal.ElevenWeilKernel

namespace Proofs.Beal.ElevenWeilPrimeWeight

/-- The weight as a function of the ideal norm and its power exponent, as in B82. -/
noncomputable def primeWeight (B : ℝ) (q j : ℕ) : ℝ :=
  4 * log q * scaledKernel B (log (q^j : ℕ)) / (1 + (q^j : ℕ))

private theorem sqrt_mul_cosh_log_half {n : ℝ} (hn : 0 < n) :
    √n * cosh (log n / 2) = (1+n)/2 := by
  rw [cosh_eq, Real.exp_neg, Real.exp_half, Real.exp_log hn]
  field_simp [Real.sqrt_ne_zero'.mpr hn]
  nlinarith only [Real.sq_sqrt hn.le]

/-- The square-root and hyperbolic denominator in the explicit formula give exactly
the rational denominator in the prime-power weight. -/
theorem explicit_eq_primeWeight (B : ℝ) {q j : ℕ} (hq : 2 ≤ q) :
    (2 * log q / √(q^j : ℕ)) * (scaledKernel B (log (q^j : ℕ)) / cosh (log (q^j : ℕ)/2)) =
      primeWeight B q j := by
  have hn : 0 < ((q^j : ℕ) : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < q) j)
  rw [div_mul_div_comm, sqrt_mul_cosh_log_half hn, div_div_eq_mul_div]
  unfold primeWeight
  ring

/-- For a positive exponent the archive uses log(n)/j in place of log(q). -/
theorem primeWeight_eq_archived (B : ℝ) {q j n : ℕ} (hj : 0 < j) (hn : n = q^j) :
    primeWeight B q j =
      4 * log n * normalizedKernel (log n/B) / ((j : ℝ) * (1+n)) := by
  subst n
  unfold primeWeight scaledKernel
  have hlog : log ((q^j : ℕ) : ℝ) = (j : ℝ) * log q := by rw [Nat.cast_pow, Real.log_pow]
  rw [hlog]
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hn' : 0 < 1 + ((q^j : ℕ) : ℝ) := by positivity
  field_simp

private theorem scaled_nonneg (B x : ℝ) : 0 ≤ scaledKernel B x := by
  have hb (y : ℝ) : 0 ≤ bump y := by
    unfold bump
    split <;> positivity
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4/3)
    (integral_nonneg (fun y => mul_nonneg (hb y) (hb (y+x/B))))

/-- Nonnegativity on the full domain of the B82 weight function. -/
theorem primeWeight_nonneg (B : ℝ) (q j : ℕ) : 0 ≤ primeWeight B q j := by
  have hlog : 0 ≤ log q := by
    cases q with
    | zero => simp
    | succ q => exact log_nonneg (by exact_mod_cast Nat.succ_pos q)
  unfold primeWeight
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlog) (scaled_nonneg _ _)) (by positivity)

/-- The integer cutoff is the floor of exp(2B), the endpoint of the test support
in the prime-power variable. -/
theorem primeWeight_zero_of_cutoff_lt {B : ℝ} (hB : 0 < B) {q j : ℕ}
    (hcut : ⌊exp (2*B)⌋₊ < q^j) : primeWeight B q j = 0 := by
  have hn : exp (2*B) < ((q^j : ℕ) : ℝ) := Nat.lt_of_floor_lt hcut
  have hlog : 2 * B < log (q^j : ℕ) := (Real.lt_log_iff_exp_lt (lt_trans (exp_pos _) hn)).mpr hn
  rw [primeWeight, scaledKernel, normalizedKernel_of_two_lt ((lt_div_iff₀ hB).mpr hlog),
    mul_zero, zero_div]

/-- On the positive support the archived kernel is the explicit trigonometric
expression evaluated by the finite verifier. -/
theorem primeWeight_eq_closedForm {B : ℝ} (hB : 0 < B) {q j : ℕ} (hq : 2 ≤ q) (hj : 0 < j)
    (hcut : q^j ≤ ⌊exp (2*B)⌋₊) :
    primeWeight B q j = 4 * log (q^j : ℕ) * closedForm (log (q^j : ℕ)/B) /
      ((j : ℝ) * (1 + (q^j : ℕ))) := by
  have hn : 0 < ((q^j : ℕ) : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < q) j)
  have h0 : 0 ≤ log (q^j : ℕ) := log_nonneg (by exact_mod_cast (Nat.one_le_pow j q (by omega)))
  have h2 : log (q^j : ℕ) ≤ 2*B := (Real.log_le_iff_le_exp hn).mpr ((Nat.le_floor_iff (exp_pos _).le).mp hcut)
  rw [primeWeight_eq_archived B hj rfl,
    normalizedKernel_eq_closedForm (div_nonneg h0 hB.le) ((div_le_iff₀ hB).mpr h2)]

/-- The finite verifier's integer support cutoff at B = 62/5. Raising to the
fifth power reduces the comparison to the certified rational enclosure of exp(1). -/
theorem b15_cutoff : ⌊exp (2*b15Width)⌋₊ = 58952625459 := by
  obtain ⟨hl, hu⟩ := abs_le.mp Real.exp_one_near_20
  have heLo : (2.71828182845904523 : ℝ) ≤ exp 1 := by linarith
  have heHi : exp 1 ≤ 2.71828182845904524 := by linarith
  have hpow : exp (2*b15Width)^5 = exp 1^124 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num [b15Width]
  apply (Nat.floor_eq_iff (exp_pos _).le).mpr
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (exp_pos _).le
    rw [hpow]
    calc
      _ ≤ (2.71828182845904523 : ℝ)^124 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) heLo 124
  · apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
    rw [hpow]
    calc
      _ ≤ (2.71828182845904524 : ℝ)^124 := pow_le_pow_left₀ (exp_pos _).le heHi 124
      _ < _ := by norm_num

theorem b15_primeWeight_zero_of_cutoff_lt {q j : ℕ} (hn : 58952625459 < q^j) :
    primeWeight b15Width q j = 0 :=
  primeWeight_zero_of_cutoff_lt (by norm_num [b15Width]) (b15_cutoff.symm ▸ hn)

end Proofs.Beal.ElevenWeilPrimeWeight
