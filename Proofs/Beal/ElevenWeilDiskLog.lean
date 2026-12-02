module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.LogDeriv

/-! # Interior logarithmic derivative of a zero-free analytic function on a disc -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilDiskLog

open Complex Metric Set Filter
open scoped Topology

/-- A normalized holomorphic logarithm of g/g(c) on a zero-free disc, with its derivative. -/
theorem exists_normalized_log {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (hn : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt L (logDeriv g z) z) ∧
      ∀ z ∈ ball c R, exp (L z) * g c = g z := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball c R) := (hg.deriv isOpen_ball).div hg hn
  obtain ⟨L, hLc, hL⟩ := hd.isExactOn_ball.with_val_at c 0
  let F := fun z => exp (-L z) * g z
  have hF (z : ℂ) (hz : z ∈ ball c R) : HasDerivAt F 0 z := by
    have h := (hL z hz).neg.cexp.mul (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    convert h using 1
    rw [logDeriv_apply]
    field_simp [hn z hz]
    ring
  refine ⟨L, hLc, hL, fun z hz => ?_⟩
  have he : F z = F c := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hF w hw).deriv) hz (mem_ball_self hR)
  have hz' : exp (-L z) * g z = g c := by simpa [F, hLc] using he
  rw [← hz', ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- Borel–Carathéodory on the outer disc and Cauchy on a circle of radius δ about z give
an interior estimate in terms of the central logarithmic gap. -/
theorem norm_logDeriv_le {g : ℂ → ℂ} {c z : ℂ} {R r δ M : ℝ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (hR : r+δ < R) (hz : dist z c ≤ r)
    (hg : DifferentiableOn ℂ g (ball c R)) (hn : ∀ w ∈ ball c R, g w ≠ 0)
    (hM : ∀ w ∈ ball c R, ‖g w‖ ≤ M) :
    ‖logDeriv g z‖ ≤ 2 * (Real.log M - Real.log ‖g c‖) * (r+δ) / (R-(r+δ)) / δ := by
  have hR₀ : 0 < R := by linarith
  have hc : c ∈ ball c R := mem_ball_self hR₀
  obtain ⟨L, hLc, hL, hrep⟩ := exists_normalized_log hR₀ hg hn
  have hd : DifferentiableOn ℂ L (ball c R) :=
    fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
  let b := Real.log M - Real.log ‖g c‖
  have hb : 0 ≤ b := sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (hn c hc)) (hM c hc))
  have hRe (w : ℂ) (hw : w ∈ ball c R) : (L w).re ≤ b := by
    have he := congrArg (fun v : ℂ => Real.log ‖v‖) (hrep w hw)
    simp only [norm_mul, norm_exp, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr (hn c hc)),
      Real.log_exp] at he
    have hl := Real.log_le_log (norm_pos_iff.mpr (hn w hw)) (hM w hw)
    dsimp [b]
    linarith
  have htrans (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : w+c ∈ ball c R := by
    simpa [mem_ball, dist_eq_norm] using hw
  have hD : DifferentiableOn ℂ (fun w => L (w+c)) (ball 0 R) :=
    hd.comp (differentiable_id.add_const c).differentiableOn htrans
  have hdisk (w : ℂ) (hw : w ∈ closedBall z δ) : dist w c ≤ r+δ := by
    have hdist : dist w z ≤ δ := hw
    linarith [dist_triangle w z c]
  have hsub : closedBall z δ ⊆ ball c R := fun w hw => (hdisk w hw).trans_lt hR
  have hzR : z ∈ ball c R := lt_of_le_of_lt hz (by linarith)
  let bound := fun v : ℝ => 2*v*(r+δ)/(R-(r+δ))/δ
  have hbound (v : ℝ) (hv : b < v) : ‖logDeriv g z‖ ≤ bound v := by
    have hv₀ := hb.trans_lt hv
    rw [← (hL z hzR).deriv]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ (hd.diffContOnCl_ball hsub)
    intro w hw
    have hdist : ‖w-c‖ ≤ r+δ := by simpa [dist_eq_norm] using hdisk w (sphere_subset_closedBall hw)
    have hbc := Complex.borelCaratheodory_zero hv₀ hD (fun a ha => (hRe (a+c) (htrans a ha)).trans hv.le)
      hR₀ (z := w-c) (mem_ball_zero_iff.mpr (hdist.trans_lt hR)) (by simpa using hLc)
    simp only [sub_add_cancel] at hbc
    apply hbc.trans
    apply div_le_div₀ (by positivity) _ (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left hdist (by positivity)
  have hcont : Continuous bound := by dsimp [bound]; fun_prop
  change ‖logDeriv g z‖ ≤ bound b
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => ‖logDeriv g z‖)
    (b := 𝓝[>] b) tendsto_const_nhds (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (s := Ioi b)] with v hv
  exact hbound v hv

/-- Concrete radii covering the horizontal contour from real part −1 to 2 even
with a unit shift in centre height. -/
theorem norm_logDeriv_le_432 {g : ℂ → ℂ} {c z : ℂ} {M : ℝ} (hz : dist z c ≤ 13/4)
    (hg : DifferentiableOn ℂ g (ball c (7/2))) (hn : ∀ w ∈ ball c (7/2), g w ≠ 0)
    (hM : ∀ w ∈ ball c (7/2), ‖g w‖ ≤ M) :
    ‖logDeriv g z‖ ≤ 432 * (Real.log M - Real.log ‖g c‖) := by
  convert norm_logDeriv_le (δ := 1/8) (by norm_num) (by norm_num) (by norm_num) hz hg hn hM using 1
  ring

end Proofs.Beal.ElevenWeilDiskLog
