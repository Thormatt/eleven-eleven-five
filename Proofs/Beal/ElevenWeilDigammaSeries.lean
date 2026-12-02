module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Convex.Deriv

/-! # The normally convergent reciprocal differences for the digamma function -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilDigammaSeries

open Set Filter Complex Real
open scoped Topology

private def realPsi := deriv (Real.log ∘ Real.Gamma)

private theorem differentiable_logGamma {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
  (Real.differentiableAt_Gamma fun n => by linarith).log (Real.Gamma_pos_of_pos hx).ne'

private theorem psi_real {x : ℝ} (hx : 0 < x) : digamma (x : ℂ) = (realPsi x : ℂ) := by
  have hg := (Real.differentiableAt_Gamma (s := x) fun n => by linarith).hasDerivAt
  have hc := (Complex.hasDerivAt_Gamma_of_re_pos (s := (x:ℂ)) hx).differentiableAt.hasDerivAt
  have hder : deriv Complex.Gamma (x:ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
    have hre := hc.comp_ofReal.deriv.symm
    simp only [Complex.Gamma_ofReal] at hre
    exact hre.trans hg.ofReal_comp.deriv
  rw [digamma_def, logDeriv_apply, hder, Complex.Gamma_ofReal]
  unfold realPsi
  rw [Function.comp_def, deriv.log hg.differentiableAt (Real.Gamma_pos_of_pos hx).ne',
    Complex.ofReal_div]

private theorem nonpole {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := by
  intro h
  rw [h] at hz
  simp only [neg_re, natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem squeezed {x : ℝ} (hx : 1 < x) (hxx : x < 2) (n : ℕ) :
    ‖digamma ((x : ℂ) + n) - digamma (1 + (n : ℂ))‖ ≤ 1/((n : ℝ)+1) := by
  have hmono := Real.convexOn_log_Gamma.monotoneOn_deriv (fun y hy => differentiable_logGamma hy)
  have hlo : realPsi (1+n) ≤ realPsi (x+n) := hmono (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) (by linarith)
  have hhi : realPsi (x+n) ≤ realPsi ((1+n)+1) := hmono (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) (by linarith)
  have hp : 0 < 1+(n:ℝ) := by positivity
  have hadd := digamma_apply_add_one (1+(n:ℂ)) (nonpole (by simpa using hp))
  have hreal : realPsi ((1+n)+1) = realPsi (1+n) + (1+(n:ℝ))⁻¹ := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      psi_real (x := (1+n)+1) (by positivity), psi_real hp, Complex.ofReal_inv] using hadd
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
    psi_real (x := x+n) (by positivity)]
  rw [show 1+(↑(n:ℝ):ℂ) = ↑(1+(n:ℝ)) by push_cast; rfl, psi_real hp,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo)]
  rw [hreal] at hhi
  rw [add_comm (n:ℝ), one_div]
  linarith

/-- Factoring z−1 out leaves a normally convergent series, including near the real axis. -/
def reciprocalProduct (n : ℕ) (z : ℂ) : ℂ := ((1+(n:ℂ))*(z+n))⁻¹

private def tailBound (n : ℕ) : ℝ := 1/((n:ℝ)+1)^2

private theorem tail_summable : Summable tailBound := by
  change Summable (fun n : ℕ => 1/((n:ℝ)+1)^2)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2))

private theorem tail_le (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖reciprocalProduct (n+1) z‖ ≤ tailBound n := by
  have h₁ : (n:ℝ)+1 ≤ ‖1+((n+1:ℕ):ℂ)‖ :=
    le_trans (by push_cast; simp) (Complex.re_le_norm _)
  have h₂ : (n:ℝ)+1 ≤ ‖z+((n+1:ℕ):ℂ)‖ :=
    le_trans (by push_cast; simp; linarith) (Complex.re_le_norm _)
  unfold reciprocalProduct tailBound
  rw [norm_inv, norm_mul, one_div]
  apply inv_anti₀ (by positivity : 0 < ((n:ℝ)+1)^2)
  rw [sq]
  exact mul_le_mul h₁ h₂ (by positivity) (norm_nonneg _)

private theorem prod_summable {z : ℂ} (hz : 0 < z.re) : Summable (fun n => reciprocalProduct n z) := by
  apply (summable_nat_add_iff 1).mp
  exact tail_summable.of_norm_bounded fun n => tail_le n hz

private theorem delta (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (1+(n:ℂ))⁻¹ - (z+n)⁻¹ = (z-1)*reciprocalProduct n z := by
  have h1 : 1+(n:ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+n ≠ 0)
  have h2 : z+n ≠ 0 := by
    intro h
    exact nonpole hz n (eq_neg_of_add_eq_zero_left h)
  unfold reciprocalProduct
  field_simp
  ring

private def candidate (z : ℂ) : ℂ :=
  digamma 1 + (z-1) * ∑' n, reciprocalProduct n z

private theorem candidate_real {x : ℝ} (hx : 1 < x) (hxx : x < 2) :
    digamma (x:ℂ) = candidate x := by
  have hpos : 0 < (x:ℂ).re := hx.trans' zero_lt_one
  have zeroLim : Tendsto (fun n : ℕ => digamma ((x:ℂ)+n)-digamma (1+(n:ℂ))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => squeezed hx hxx n) tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((prod_summable hpos).hasSum.mul_left ((x:ℂ)-1)).tendsto_sum_nat
  have heq (n : ℕ) : digamma ((x:ℂ)+n)-digamma (1+(n:ℂ)) =
      (digamma x - digamma 1) - ∑ k ∈ Finset.range n, ((x:ℂ)-1)*reciprocalProduct k x := by
    rw [digamma_apply_add_nat (nonpole hpos), digamma_apply_add_nat (nonpole (by norm_num : 0 < (1:ℂ).re))]
    simp_rw [← delta _ hpos]
    rw [Finset.sum_sub_distrib]
    abel
  simp_rw [heq] at zeroLim
  have lim := tendsto_nhds_unique zeroLim (tendsto_const_nhds.sub h)
  unfold candidate
  linear_combination -lim

private theorem candidate_analytic : AnalyticOnNhd ℂ candidate {z : ℂ | 0 < z.re} := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hn (n : ℕ) : DifferentiableOn ℂ (reciprocalProduct n) U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hn1 : 1+(n:ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+n ≠ 0)
    have hn2 : z+n ≠ 0 := fun h => nonpole hz n (eq_neg_of_add_eq_zero_left h)
    unfold reciprocalProduct
    fun_prop (disch := exact mul_ne_zero hn1 hn2)
  have ht := Complex.differentiableOn_tsum_of_summable_norm tail_summable (fun n => hn (n+1)) hU
    (fun n z hz => tail_le n hz)
  apply DifferentiableOn.analyticOnNhd _ hU
  have he (z : ℂ) (hz : z ∈ U) :
      candidate z = digamma 1 + (z-1)*(reciprocalProduct 0 z + ∑' n, reciprocalProduct (n+1) z) := by
    rw [candidate, (prod_summable hz).tsum_eq_zero_add]
  exact ((differentiableOn_const (digamma 1)).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul
    ((hn 0).add ht))).congr he

/-- Euler's reciprocal-difference expansion on the full open right half-plane. -/
theorem digamma_hasSum {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun n : ℕ => (1+(n:ℂ))⁻¹ - (z+n)⁻¹) (digamma z - digamma 1) := by
  let U := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hΓ : AnalyticOnNhd ℂ Complex.Gamma U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact fun s hs => (Complex.hasDerivAt_Gamma_of_re_pos hs).differentiableAt.differentiableWithinAt
  have hψ : AnalyticOnNhd ℂ digamma U := fun s hs =>
    (hΓ s hs).deriv.div (hΓ s hs) (Gamma_ne_zero_of_re_pos hs)
  let a : ℝ := 3/2
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a) (𝓝[≠] (a:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by
        filter_upwards [self_mem_nhdsWithin (s := ({a}ᶜ : Set ℝ))] with t ht
        change (t:ℂ) ≠ (a:ℂ)
        exact Complex.ofReal_injective.ne (show t ≠ a from ht)⟩
  have hmatch : digamma z = candidate z := by
    apply hψ.eqOn_of_preconnected_of_frequently_eq candidate_analytic (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := (a:ℂ)) (by norm_num [U,a]) _ hz
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Ioo_mem_nhds (by norm_num [a] : 1 < a) (by norm_num [a] : a < 2))] with t h
    exact candidate_real h.1 h.2
  simp_rw [delta _ hz, hmatch, candidate, add_sub_cancel_left]
  exact (prod_summable hz).hasSum.mul_left _

end Proofs.Beal.ElevenWeilDigammaSeries
