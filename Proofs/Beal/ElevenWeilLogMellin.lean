module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The real Mellin integral in logarithmic radius -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilLogMellin

open MeasureTheory Set
open scoped ENNReal

/-- A real kernel at a real Mellin argument has the ordinary logarithmic-radius integral
as its value. Absolute convergence transfers through the same substitution. -/
theorem hasMellin_log_real {f : ℝ → ℝ} {σ : ℝ} {m : ℂ}
    (h : HasMellin (fun r => (f r : ℂ)) (σ : ℂ) m) :
    m = ((∫ u : ℝ, Real.exp (u * σ) * f (Real.exp u) : ℝ) : ℂ) ∧
      Integrable (fun u : ℝ => Real.exp (u * σ) * f (Real.exp u)) := by
  let g (t : ℝ) := (t : ℂ) ^ ((σ : ℂ) - 1) • (f t : ℂ)
  have hp (u : ℝ) : (Real.exp u : ℂ) ^ ((σ : ℂ) - 1) =
      (Real.exp (u * (σ - 1)) : ℂ) := by
    rw [Real.exp_mul, Complex.ofReal_cpow (Real.exp_pos u).le]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  have he (u : ℝ) : Real.exp u • g (Real.exp u) =
      ((Real.exp (u * σ) * f (Real.exp u) : ℝ) : ℂ) := by
    calc
      _ = (((Real.exp u * Real.exp (u * (σ-1))) * f (Real.exp u) : ℝ) : ℂ) := by
        simp only [g, Complex.real_smul, smul_eq_mul, hp, Complex.ofReal_mul, mul_assoc]
      _ = _ := by rw [← Real.exp_add, show u + u * (σ-1) = u * σ by ring]
  have hconv := (integrable_comp_exp g).mpr h.1
  have hval := integral_comp_exp g
  simp_rw [he] at hconv hval
  rw [integral_complex_ofReal] at hval
  refine ⟨h.2.symm.trans hval.symm, ?_⟩
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hconv.re

/-- For a kernel nonnegative on positive radii, the logarithmic integral retains the
entire value in the extended nonnegative reals. -/
theorem hasMellin_log_nonneg {f : ℝ → ℝ} {σ : ℝ} {m : ℂ}
    (h : HasMellin (fun r => (f r : ℂ)) (σ : ℂ) m) (hf : ∀ r > 0, 0 ≤ f r) :
    m = (m.re : ℂ) ∧ 0 ≤ m.re ∧
      ENNReal.ofReal m.re = ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (u * σ)) *
        ENNReal.ofReal (f (Real.exp u)) := by
  obtain ⟨hval, hint⟩ := hasMellin_log_real h
  have hpos (u : ℝ) : 0 ≤ Real.exp (u * σ) * f (Real.exp u) :=
    mul_nonneg (Real.exp_pos _).le (hf _ (Real.exp_pos u))
  rw [hval, Complex.ofReal_re]
  refine ⟨rfl, integral_nonneg hpos, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hpos)]
  exact lintegral_congr fun u => ENNReal.ofReal_mul (Real.exp_pos _).le

end Proofs.Beal.ElevenWeilLogMellin
