module

public import Proofs.Beal.ElevenWeilLogDerivative
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane

/-! # Euler logarithm and nonvanishing of the ordinary class-sign series -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilEulerLog

open NumberField ElevenWeilInterface ElevenClassCharacterTest ElevenWeilClassSeries
open ElevenWeilMangoldt ElevenWeilLogDerivative Filter
open scoped NumberField nonZeroDivisors Classical Topology

variable {L : Type*} [Field L] [NumberField L]
local notation "O" => 𝓞 L

/-- Coefficients of the Euler logarithm, divided by the logarithm of the norm. -/
def eulerCoeff (χ : ClassGroup O →* ℤˣ) (n : ℕ) : ℂ :=
  mangoldtCoeff χ n / Complex.log n

private theorem mangoldt_eq_zero (χ : ClassGroup O →* ℤˣ) {n : ℕ} (hn : n ≤ 1) :
    mangoldtCoeff χ n = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  have h := two_le_primeNorm z.val.1
  have h' : primeNorm z.val.1 ≤ primeNorm z.val.1 ^ z.val.2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := primeNorm z.val.1) (by omega)
      (show 1 ≤ z.val.2 from z.property.1)
  exact False.elim (by have := z.property.2; omega)

private theorem logMul_eulerCoeff (χ : ClassGroup O →* ℤˣ) :
    LSeries.logMul (eulerCoeff χ) = mangoldtCoeff χ := by
  funext n
  by_cases hn : n ≤ 1
  · simp [LSeries.logMul, eulerCoeff, mangoldt_eq_zero χ hn]
  · have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hne : Complex.log n ≠ 0 := by
      rw [← Complex.natCast_log]
      exact_mod_cast hpos.ne'
    unfold LSeries.logMul eulerCoeff
    field_simp

theorem eulerCoeff_summable (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (eulerCoeff χ) s := by
  apply (mangoldt_summable χ hs).norm.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with n hn
  have hexp : Real.exp 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    simpa using (Real.log_le_log (Real.exp_pos 1) hexp)
  apply LSeries.norm_term_le
  rw [eulerCoeff, norm_div, ← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ Real.log (n : ℝ))]
  exact div_le_self (norm_nonneg _) hlog

private theorem abscissa_le {f : ℕ → ℂ}
    (hf : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable f s) :
    LSeries.abscissaOfAbsConv f ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => hf (s := (y : ℂ)) hy

private theorem signedCoeff_one (χ : ClassGroup O →* ℤˣ) : signedCoeff L χ 1 = 1 := by
  let I : NormIdeals L 1 := ⟨1, by simp⟩
  have huniq (J : NormIdeals L 1) : J = I := by
    apply Subtype.ext
    apply Subtype.ext
    change J.1.1 = (1 : Ideal O)
    rw [Ideal.one_eq_top]
    exact Ideal.absNorm_eq_one_iff.mp J.property
  rw [signedCoeff_eq_sum_ideals, Finset.sum_eq_single I]
  · simp [I]
  · intro J _ hJ
    exact (hJ (huniq J)).elim
  · simp

private theorem hasDerivAt_euler (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries (eulerCoeff χ)) (-(LSeries (mangoldtCoeff χ) s)) s := by
  have h := LSeries_hasDerivAt (f := eulerCoeff χ) (s := s)
    ((abscissa_le (eulerCoeff_summable χ)).trans_lt (by exact_mod_cast hs))
  rwa [logMul_eulerCoeff] at h


/-- The Euler logarithm exponentiates to the ordinary ideal class-sign series. -/
theorem classLSeries_eq_exp (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    classLSeries L χ s = Complex.exp (LSeries (eulerCoeff χ) s) := by
  let F : ℂ → ℂ := fun z => classLSeries L χ z * Complex.exp (-(LSeries (eulerCoeff χ) z))
  have hd (z : ℂ) (hz : 1 < z.re) : HasDerivAt F 0 z := by
    have h := (hasDerivAt_classLSeries χ hz).mul ((hasDerivAt_euler χ hz).neg.cexp)
    convert h using 1
    ring
  have hconst {x y : ℂ} (hx : 1 < x.re) (hy : 1 < y.re) : F x = F y := by
    apply (Complex.isOpen_re_gt 1).is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    · exact fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
    · exact fun z hz => (hd z hz).deriv
    · exact hx
    · exact hy
  have ha := LSeries.tendsto_atTop ((abscissa_le (signedCoeff_summable L χ)).trans_lt (EReal.coe_lt_top 1))
  have hb := LSeries.tendsto_atTop ((abscissa_le (eulerCoeff_summable χ)).trans_lt (EReal.coe_lt_top 1))
  rw [signedCoeff_one] at ha
  have hb0 : eulerCoeff χ 1 = 0 := by simp [eulerCoeff]
  rw [hb0] at hb
  have hF : Tendsto (fun t : ℝ => F t) atTop (𝓝 1) := by
    simpa [F, classLSeries] using ha.mul (Complex.continuous_exp.continuousAt.tendsto.comp hb.neg)
  have hc : Tendsto (fun _ : ℝ => F s) atTop (𝓝 1) := by
    apply hF.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact hconst (by exact ht) hs
  have he : F s = 1 := tendsto_nhds_unique tendsto_const_nhds hc
  change classLSeries L χ s * Complex.exp (-(LSeries (eulerCoeff χ) s)) = 1 at he
  rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at he
  exact he

theorem classLSeries_ne_zero (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    classLSeries L χ s ≠ 0 :=
  classLSeries_eq_exp χ hs ▸ Complex.exp_ne_zero _

/-- No nonvanishing hypothesis is needed for the logarithmic derivative on Re(s)>1. -/
theorem logDeriv_classLSeries (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (classLSeries L χ) s = -LSeries (mangoldtCoeff χ) s := by
  rw [logDeriv_apply, (hasDerivAt_classLSeries χ hs).deriv]
  field_simp [classLSeries_ne_zero χ hs]

end Proofs.Beal.ElevenWeilEulerLog
