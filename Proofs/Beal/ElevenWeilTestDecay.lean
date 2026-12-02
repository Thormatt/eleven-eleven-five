module

public import Proofs.Beal.ElevenWeilTestFourier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniform fourth-order decay of the compact test transform on a vertical strip -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilTestDecay

open Set Real MeasureTheory ElevenWeilStrip ElevenWeilAutocorrelation
open ElevenWeilTestSmooth ElevenWeilTestFourier
open scoped Topology FourierTransform

/-- Each spatial derivative uses one joint derivative in the fixed direction (0,1). -/
private theorem slice_deriv {m : ℕ} {F : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ (m+1 : ℕ) F) :
    ContDiff ℝ m (fun p : ℝ × ℝ => deriv (fun x => F (p.1,x)) p.2) := by
  have he (p : ℝ × ℝ) :
      deriv (fun x => F (p.1,x)) p.2 = fderiv ℝ F p (0,1) := by
    have hp : HasDerivAt (fun x : ℝ => (p.1,x)) (0,1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact ((hf.differentiable (by exact_mod_cast Nat.succ_ne_zero m)).differentiableAt
      (x := p)).hasFDerivAt.comp_hasDerivAt p.2 hp |>.deriv
  simp_rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem slice_iterated {F : ℝ × ℝ → ℂ} (m n : ℕ) (hf : ContDiff ℝ (m+n : ℕ) F) :
    ContDiff ℝ m (fun p : ℝ × ℝ => iteratedDeriv n (fun x => F (p.1,x)) p.2) := by
  induction n generalizing m with
  | zero => simpa only [iteratedDeriv_zero, Nat.add_zero] using hf
  | succ n ih =>
    have h := ih (m+1) (by simpa only [show m+1+n = m+(n+1) by omega] using hf)
    simpa only [iteratedDeriv_succ] using slice_deriv h

/-- Bound the integral over each slice by a single rectangle supremum times the slice length. -/
private theorem uniform_integral {G : ℝ × ℝ → ℂ} {T : ℝ} (hG : Continuous G)
    (hs : ∀ σ x, x ∉ Icc (-T) T → G (σ,x) = 0) :
    ∃ C : ℝ, ∀ σ ∈ Icc (-1 : ℝ) 2, (∫ x : ℝ, ‖G (σ,x)‖) ≤ C := by
  let D := Icc (-T) T
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 2) |>.prod
    (isCompact_Icc (a := -T) (b := T))).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨∫ _x in D, M, fun σ hσ => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
    (fun x hx => by simp only [hs σ x hx, norm_zero])]
  have hslice : Continuous (fun x : ℝ => ‖G (σ,x)‖) :=
    (hG.comp (continuous_const.prodMk continuous_id)).norm
  exact setIntegral_mono_on (hslice.continuousOn.integrableOn_compact isCompact_Icc)
    (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
    (fun x hx => hM (σ,x) ⟨hσ,hx⟩)

/-- One constant controls the actual B15 transform on every vertical line in the contour strip. -/
theorem uniform_fourth_order {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, ∀ σ ∈ Icc (-1 : ℝ) 2, ∀ u : ℝ,
      (1 + |u|^4) * ‖compactTransform (scaledKernel B) (2*B) (line σ u)‖ ≤ C := by
  let F : ℝ × ℝ → ℂ := fun p => tilted (scaledKernel B) p.1 p.2
  have hh := scaledKernel_contDiff_four B
  have hF : ContDiff ℝ 4 F := by
    have hc : ContDiff ℝ 4 (fun p : ℝ × ℝ => scaledKernel B p.2 / Real.cosh (p.2/2)) := by
      fun_prop (disch := intros; positivity)
    have hcast : ContDiff ℝ 4 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    have h₁ : ContDiff ℝ 4 (fun p : ℝ × ℝ => (p.1 : ℂ)) := hcast.comp contDiff_fst
    have h₂ : ContDiff ℝ 4 (fun p : ℝ × ℝ => (p.2 : ℂ)) := hcast.comp contDiff_snd
    dsimp only [F, tilted]
    exact (hcast.comp hc).mul (by fun_prop)
  have hs (σ x : ℝ) (hx : x ∉ Icc (-(2*B)) (2*B)) : F (σ,x) = 0 := by
    simp [F, tilted, scaledKernel_zero_of_notMem hB hx]
  let G (k : ℕ) (p : ℝ × ℝ) := iteratedDeriv k (fun x => F (p.1,x)) p.2
  have hGs (k : ℕ) (σ x : ℝ) (hx : x ∉ Icc (-(2*B)) (2*B)) : G k (σ,x) = 0 := by
    have he : (fun y : ℝ => F (σ,y)) =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using hs σ y hy
    exact (he.iteratedDeriv_eq k).trans iteratedDeriv_const_zero
  have hG (k : ℕ) (hk : k ≤ 4) : Continuous (G k) :=
    (slice_iterated 0 k (by simpa using hF.of_le (show (k : WithTop ℕ∞) ≤ 4 by exact_mod_cast hk))).continuous
  obtain ⟨C₀,h₀⟩ := uniform_integral hF.continuous hs
  obtain ⟨C₄,h₄⟩ := uniform_integral (hG 4 le_rfl) (hGs 4)
  refine ⟨C₀ + ((2*π)^4)⁻¹ * C₄, fun σ hσ u => ?_⟩
  rw [compactTransform_line hh.continuous (scaledKernel_even B) (by positivity)
    (fun _ => scaledKernel_zero_of_notMem hB) σ u]
  have hslice : ContDiff ℝ 4 (fun x : ℝ => F (σ,x)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hi (k : ℕ) (hk : k ≤ 4) : Integrable (iteratedDeriv k (fun x : ℝ => F (σ,x))) :=
    ((hG k hk).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (hGs k σ))
  exact (Real.one_add_pow_mul_norm_fourier_le (n := 4) hslice hi u).trans
    (add_le_add (h₀ σ hσ) (mul_le_mul_of_nonneg_left (h₄ σ hσ) (by positivity)))

end Proofs.Beal.ElevenWeilTestDecay
