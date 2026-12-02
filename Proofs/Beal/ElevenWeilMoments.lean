module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary upper bounds on two archimedean moments

The substitution (q=e^{-x}) gives integrable majorants which are finite sums
of polynomials times exponentials. -/

@[expose] public section

open MeasureTheory Set Real

namespace Proofs.Beal.ElevenWeilMoments

private noncomputable def moment (n k : ℕ) (x : ℝ) := x^n * exp (-(k*x))

private theorem moment_integrable (n k : ℕ) (hk : 0 < k) : IntegrableOn (moment n k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := (k : ℝ))
    (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) (by exact_mod_cast hk)
  change IntegrableOn (fun x : ℝ => x^n * exp (-(k*x))) (Ioi 0)
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h

private theorem moment_integral (n k : ℕ) (hk : 0 < k) :
    ∫ x in Ioi (0 : ℝ), moment n k x = (1 / (k : ℝ)) ^ (n + 1) * n.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := (k : ℝ))
    (by positivity) (by exact_mod_cast hk)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at h
  simpa only [moment, Real.rpow_natCast] using h

private theorem moment_eq (n k : ℕ) (x : ℝ) : moment n k x = x^n * (exp (-x))^k := by
  unfold moment
  rw [← Real.exp_nat_mul]
  congr 2
  ring

private noncomputable def coshMajorant (x : ℝ) :=
  2 * moment 2 1 x - 4 * moment 2 2 x + 6 * moment 2 3 x

private noncomputable def sinhMajorant (x : ℝ) :=
  2 * moment 2 1 x + 2 * moment 2 3 x + 2 * moment 2 5 x + moment 1 5 x

private theorem coshMajorant_integrable : IntegrableOn coshMajorant (Ioi 0) :=
  (((moment_integrable 2 1 (by decide)).const_mul 2).sub
    ((moment_integrable 2 2 (by decide)).const_mul 4)).add
    ((moment_integrable 2 3 (by decide)).const_mul 6)

private theorem sinhMajorant_integrable : IntegrableOn sinhMajorant (Ioi 0) :=
  ((((moment_integrable 2 1 (by decide)).const_mul 2).add
    ((moment_integrable 2 3 (by decide)).const_mul 2)).add
    ((moment_integrable 2 5 (by decide)).const_mul 2)).add
    (moment_integrable 1 5 (by decide))

private theorem le_coshMajorant (x : ℝ) : x^2 / (2 * cosh (x/2)^2) ≤ coshMajorant x := by
  let q := exp (-x)
  have hq : 0 < q := exp_pos _
  have hpos : 0 < 1 + q := by positivity
  have hxinv : exp x = q⁻¹ := by simpa only [q, neg_neg] using (exp_neg (-x))
  have hd : 2 * cosh (x/2)^2 = (1+q)^2 / (2*q) := by
    have hd' := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hd'
    have hdouble : 2 * cosh (x/2)^2 = cosh x + 1 := by
      linarith only [hd', Real.cosh_sq_sub_sinh_sq (x/2)]
    rw [hdouble, cosh_eq, hxinv]
    change (q⁻¹+q)/2+1 = _
    field_simp
    ring
  rw [hd, div_div_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hpos)]
  simp only [coshMajorant, moment_eq, pow_one]
  change x^2 * (2*q) ≤ (2 * (x^2*q) - 4 * (x^2*q^2) + 6 * (x^2*q^3)) * (1+q)^2
  have h : 0 ≤ 2*x^2*q^4*(4+3*q) := by positivity
  linarith only [show (2 * (x^2*q) - 4 * (x^2*q^2) + 6 * (x^2*q^3)) * (1+q)^2 -
    x^2 * (2*q) = 2*x^2*q^4*(4+3*q) by ring, h]

private theorem le_sinhMajorant {x : ℝ} (hx : 0 < x) : x^2 / sinh x ≤ sinhMajorant x := by
  let q := exp (-x)
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hd : 0 < 1-q^2 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1+q by positivity)]
  have hxinv : exp x = q⁻¹ := by simpa only [q, neg_neg] using (exp_neg (-x))
  have hs : sinh x = (1-q^2)/(2*q) := by
    rw [sinh_eq, hxinv]
    change (q⁻¹-q)/2 = _
    field_simp
  have hexp : (2*x+1)*q^2 ≤ 1 := calc
    (2*x+1)*q^2 ≤ exp (2*x)*q^2 := mul_le_mul_of_nonneg_right (add_one_le_exp _) (sq_nonneg _)
    _ = 1 := by
      rw [show 2*x = x+x by ring, exp_add, hxinv]
      field_simp
  have hbase : 1 / (1-q^2) ≤ 1 + 1/(2*x) := by
    rw [div_le_iff₀ hd]
    field_simp
    linarith
  have hgeom : 1 / (1-q^2) ≤ 1 + q^2 + q^4*(1+1/(2*x)) := calc
    1 / (1-q^2) = 1 + q^2 + q^4*(1/(1-q^2)) := by field_simp; ring
    _ ≤ _ := by gcongr
  calc
    x^2 / sinh x = (2*x^2*q)*(1/(1-q^2)) := by rw [hs]; field_simp
    _ ≤ (2*x^2*q)*(1 + q^2 + q^4*(1+1/(2*x))) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = sinhMajorant x := by
      simp only [sinhMajorant, moment_eq, pow_one]
      change _ = 2*(x^2*q) + 2*(x^2*q^3) + 2*(x^2*q^5) + x*q^5
      field_simp
      ring

/-- Convergence of the archimedean second moment for the real-place weight. -/
theorem cosh_moment_integrable : IntegrableOn (fun x : ℝ => x^2 / (2 * cosh (x/2)^2)) (Ioi 0) := by
  refine coshMajorant_integrable.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact le_coshMajorant x

/-- Convergence of the archimedean second moment for the degree weight. -/
theorem sinh_moment_integrable : IntegrableOn (fun x : ℝ => x^2 / sinh x) (Ioi 0) := by
  refine sinhMajorant_integrable.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hpos := Real.sinh_pos_iff.mpr (show 0 < x from hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact le_sinhMajorant hx

/-- The second moment appearing with the real-place count is at most 31/9. -/
theorem cosh_moment_le : ∫ x : ℝ in Ioi 0, x^2 / (2 * cosh (x/2)^2) ≤ 31/9 := by
  refine (setIntegral_mono_on cosh_moment_integrable coshMajorant_integrable measurableSet_Ioi
    (fun x _ => le_coshMajorant x)).trans_eq ?_
  simp only [coshMajorant]
  rw [integral_add, integral_sub]
  · simp only [integral_const_mul]
    rw [moment_integral 2 1 (by decide), moment_integral 2 2 (by decide), moment_integral 2 3 (by decide)]
    norm_num [Nat.factorial]
  · exact (moment_integrable 2 1 (by decide)).const_mul _
  · exact (moment_integrable 2 2 (by decide)).const_mul _
  · exact ((moment_integrable 2 1 (by decide)).const_mul _).sub ((moment_integrable 2 2 (by decide)).const_mul _)
  · exact (moment_integrable 2 3 (by decide)).const_mul _

/-- The second moment appearing with the degree is at most 14243/3375. -/
theorem sinh_moment_le : ∫ x : ℝ in Ioi 0, x^2 / sinh x ≤ 14243/3375 := by
  refine (setIntegral_mono_on sinh_moment_integrable sinhMajorant_integrable measurableSet_Ioi
    (fun _ hx => le_sinhMajorant hx)).trans_eq ?_
  have h1 := (moment_integrable 2 1 (by decide)).const_mul (2 : ℝ)
  have h3 := (moment_integrable 2 3 (by decide)).const_mul (2 : ℝ)
  have h5 := (moment_integrable 2 5 (by decide)).const_mul (2 : ℝ)
  simp only [sinhMajorant]
  rw [integral_add, integral_add, integral_add]
  · simp only [integral_const_mul]
    rw [moment_integral 2 1 (by decide), moment_integral 2 3 (by decide), moment_integral 2 5 (by decide),
      moment_integral 1 5 (by decide)]
    norm_num [Nat.factorial]
  · exact h1
  · exact h3
  · exact h1.add h3
  · exact h5
  · exact (h1.add h3).add h5
  · exact moment_integrable 1 5 (by decide)

end Proofs.Beal.ElevenWeilMoments
