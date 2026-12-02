module

public import Proofs.Beal.ElevenWeilZeroPolynomial
public import Proofs.Beal.ElevenWeilZeroHeights
public import Proofs.Beal.ElevenWeilDiskLog
public import Mathlib.Analysis.Complex.AbsMax

/-! # The logarithmic derivative on horizontal segments separated from every zero -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilHorizontalLog

open Complex NumberField Metric Set
open ElevenWeilCharacterZeros ElevenWeilCharacterJensen ElevenWeilZeroHeights
open ElevenWeilZeroPolynomial ElevenWeilDiskLog ElevenWeilCharacterStrip
open ElevenWeilCharacterPair ElevenWeilRadialMeasure
open scoped Classical NumberField Topology

private theorem centre_product_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {T : ℝ}
    (hc : f (referencePoint T) ≠ 0) :
    ‖zeroPolynomial f T (referencePoint T)‖ ≤ (4:ℝ) ^ ∑ p ∈ localZeros f T, multiplicity f T p := by
  rw [zeroPolynomial, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hd := ((mem_localZeros_iff hf hc p).mp hp).1
  simpa only [mem_closedBall, dist_comm p, dist_eq_norm] using hd

private theorem pole_sum_le {f : ℂ → ℂ} {T δ : ℝ} {z : ℂ} (hδ : 0 < δ)
    (hsep : ∀ p ∈ localZeros f T, δ ≤ ‖z-p‖) :
    ‖logDeriv (zeroPolynomial f T) z‖ ≤ (∑ p ∈ localZeros f T, (multiplicity f T p : ℝ))/δ := by
  let m := multiplicity f T
  let Z := localZeros f T
  have hn (p : ℂ) (hp : p ∈ Z) : z-p ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hsep p hp))
  have hfac (p : ℂ) : DifferentiableAt ℂ (fun u : ℂ => (u-p)^m p) z :=
    (differentiableAt_id.sub_const p).pow _
  have he (p : ℂ) : logDeriv (fun u : ℂ => (u-p)^m p) z = (m p : ℂ)/(z-p) := by
    have hdiff : HasDerivAt (fun u : ℂ => u-p) 1 z := (hasDerivAt_id z).sub_const p
    rw [logDeriv_fun_pow hdiff.differentiableAt (m p), logDeriv_apply, hdiff.deriv]
    simp [div_eq_mul_inv]
  change ‖logDeriv (fun u : ℂ => ∏ p ∈ Z, (u-p)^m p) z‖ ≤ _
  rw [logDeriv_fun_prod (fun p hp => pow_ne_zero (m p) (hn p hp)) (fun p _ => hfac p)]
  simp only [he]
  calc
    ‖∑ p ∈ Z, (m p : ℂ)/(z-p)‖ ≤ ∑ p ∈ Z, ‖(m p : ℂ)/(z-p)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Z, (m p : ℝ)/δ := Finset.sum_le_sum fun p hp => by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ (hsep p hp)
    _ = _ := (Finset.sum_div ..).symm

/-- On a separated point of the inner disc, the residual contributes its central logarithmic
gap and the poles contribute at most the total multiplicity divided by the separation. -/
theorem disk_logDeriv_bound {f g : ℂ → ℂ} (hf : Differentiable ℂ f) {T M δ : ℝ} {z : ℂ}
    (hc : f (referencePoint T) ≠ 0) (hg : AnalyticOnNhd ℂ g (closedBall (referencePoint T) 5))
    (hn : ∀ w ∈ closedBall (referencePoint T) 4, g w ≠ 0)
    (heq : EqOn f (fun w => zeroPolynomial f T w * g w) (closedBall (referencePoint T) 5))
    (hM : ∀ w ∈ sphere (referencePoint T) 5, ‖f w‖ ≤ M)
    (hz : dist z (referencePoint T) ≤ 13/4) (hδ : 0 < δ) (hsep : ∀ p ∈ localZeros f T, δ ≤ ‖z-p‖) :
    ‖logDeriv f z‖ ≤ (localZeroCount f T : ℝ)/δ +
      432*(Real.log M - Real.log ‖f (referencePoint T)‖ + localZeroCount f T * Real.log 4) := by
  let c := referencePoint T
  let P := zeroPolynomial f T
  let N := ∑ p ∈ localZeros f T, multiplicity f T p
  have hN : (N : ℝ) = (localZeroCount f T : ℝ) := by
    have h : (N : ℤ) = localZeroCount f T := by simpa only [N, Nat.cast_sum] using sum_multiplicity hf T
    exact_mod_cast h
  have h5 : ball c (7/2) ⊆ closedBall c 5 := (ball_subset_ball (by norm_num)).trans ball_subset_closedBall
  have h4 : ball c (7/2) ⊆ closedBall c 4 := (ball_subset_ball (by norm_num)).trans ball_subset_closedBall
  have hgb (w : ℂ) (hw : w ∈ closedBall c 5) : ‖g w‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c 5) Metric.isBounded_ball
      (hg.differentiableOn.diffContOnCl_ball (Subset.rfl)) _ (by simpa [closure_ball c (by norm_num : (5:ℝ) ≠ 0)] using hw)
    intro v hv
    have hsv := frontier_ball_subset_sphere hv
    calc
      ‖g v‖ ≤ ‖P v‖ * ‖g v‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_on_sphere T hsv)
      _ = ‖f v‖ := by rw [heq (sphere_subset_closedBall hsv), norm_mul]
      _ ≤ M := hM v hsv
  have hgp : 0 < ‖g c‖ := norm_pos_iff.mpr (hn c (mem_closedBall_self (by norm_num)))
  have hcn : ‖f c‖ ≤ 4^N * ‖g c‖ := by
    rw [heq (mem_closedBall_self (by norm_num)), norm_mul]
    exact mul_le_mul_of_nonneg_right (centre_product_le hf hc) hgp.le
  have hcl := Real.log_le_log (norm_pos_iff.mpr hc) hcn
  rw [Real.log_mul (pow_ne_zero _ (by norm_num : (4:ℝ) ≠ 0)) hgp.ne', Real.log_pow, hN] at hcl
  have hres := norm_logDeriv_le_432 hz (hg.differentiableOn.mono h5) (fun w hw => hn w (h4 hw))
    (fun w hw => hgb w (h5 hw))
  have he : f =ᶠ[𝓝 z] fun w => P w * g w := by
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball c 5 from lt_of_le_of_lt hz (by norm_num))] with w hw
    exact heq (ball_subset_closedBall hw)
  have hP : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (norm_pos_iff.mp (hδ.trans_le (hsep p hp)))
  have hzd : z ∈ closedBall c 4 := hz.trans (by norm_num)
  have hzd5 := (closedBall_subset_closedBall (by norm_num : (4:ℝ) ≤ 5)) hzd
  have hpd : DifferentiableAt ℂ P z := DifferentiableAt.fun_finsetProd
    (fun p _ => (differentiableAt_id.sub_const p).pow _)
  have hlog : logDeriv f z = logDeriv P z + logDeriv g z := by
    rw [(logDeriv_congr_nhds he).eq_of_nhds]
    exact logDeriv_mul z hP (hn z hzd) hpd (hg z hzd5).differentiableAt
  have hp : ‖logDeriv P z‖ ≤ (localZeroCount f T : ℝ)/δ := by
    simpa only [← hN, N, Nat.cast_sum] using pole_sum_le hδ hsep
  rw [hlog]
  exact (norm_add_le _ _).trans (add_le_add hp (hres.trans (by gcongr; linarith)))

private theorem segment_dist {x t T : ℝ} (hx : x ∈ Icc (-1 : ℝ) 2) (ht : t ∈ Icc T (T+1)) :
    dist ((x:ℂ)+(t:ℂ)*I) (referencePoint T) ≤ 13/4 := by
  have h₁ : (x-2)^2 ≤ (3:ℝ)^2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
  have h₂ : (t-T)^2 ≤ (1:ℝ)^2 := sq_le_sq' (by linarith [ht.1]) (by linarith [ht.2])
  rw [dist_eq_norm, norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
  have h : (((x:ℂ)+(t:ℂ)*I) - referencePoint T).re = x-2 := by simp [referencePoint]
  have h' : (((x:ℂ)+(t:ℂ)*I) - referencePoint T).im = t-T := by simp [referencePoint]
  rw [h,h']
  exact ⟨by norm_num, by linarith⟩

private theorem sphere_uniform (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) :
    ∃ M ≥ 1, ∀ T : ℝ, ∀ w ∈ sphere (referencePoint T) 5, ‖completed K χ hχ w‖ ≤ M := by
  let P := characterPair K χ hχ
  let d : ℝ := Module.finrank ℚ K
  let M := ‖(radialJacobian K : ℂ)‖ * (endpointMass P (d * -3) + endpointMass P (d*7))
  refine ⟨max 1 M, le_max_left _ _, fun T w hw => le_trans ?_ (le_max_right _ _)⟩
  have hd : ‖w - referencePoint T‖ = 5 := by simpa only [mem_sphere, dist_eq_norm] using hw
  have hb := (abs_re_le_norm (w-referencePoint T)).trans hd.le
  rw [sub_re, show (referencePoint T).re = 2 by simp [referencePoint], abs_le] at hb
  rw [completed, norm_mul]
  exact mul_le_mul_of_nonneg_left (character_strip_bound K χ hχ
    (show -3 ≤ w.re by linarith [hb.1]) (show w.re ≤ 7 by linarith [hb.2])) (norm_nonneg _)

/-- All real parts between −1 and 2 share one quadratic bound and one separated ordinate
on each unit height interval, positive or negative. -/
theorem character_horizontal_log (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) :
    ∃ d > 0, ∃ C > 0, ∀ T : ℝ, ∃ t ∈ Icc T (T+1),
      (∀ ρ : ℂ, completed K χ hχ ρ = 0 → d/(1+|T|) ≤ |t-ρ.im|) ∧
      ∀ x ∈ Icc (-1 : ℝ) 2,
        ‖logDeriv (completed K χ hχ) ((x : ℂ)+(t : ℂ)*I)‖ ≤ C*(1+|T|)^2 := by
  let f := completed K χ hχ
  have hf := entire K χ hχ
  obtain ⟨B,hB,hn⟩ := character_local_zero_count K χ hχ
  obtain ⟨a,ha,A,hA,hRef⟩ := exists_reference_lower K χ hχ
  obtain ⟨d,hd,hsep⟩ := character_separated_height K χ hχ
  obtain ⟨M,hM,hup⟩ := sphere_uniform K χ hχ
  let L := |Real.log M - Real.log a| + A + B * Real.log 4
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨d, hd, B/d + 432*L, by positivity, fun T => ?_⟩
  obtain ⟨t, ht, hts⟩ := hsep T
  refine ⟨t, ht, hts, fun x hx => ?_⟩
  let H := 1+|T|
  let z := (x:ℂ) + (t:ℂ)*I
  let c := referencePoint T
  have hH : 1 ≤ H := by dsimp [H]; linarith [abs_nonneg T]
  have hH' := zero_lt_one.trans_le hH
  have hc : f c ≠ 0 := nonzero_right K χ hχ (by simp [c, referencePoint])
  obtain ⟨g,hg,hgn,heq⟩ := completed_exists_factor K χ hχ T
  have hdisk := disk_logDeriv_bound hf hc hg hgn heq (hup T) (segment_dist hx ht) (div_pos hd hH')
    (fun p hp => (hts p (((mem_localZeros_iff hf hc p).mp hp).2)).trans
      (by simpa [z, sub_im] using abs_im_le_norm (z-p)))
  have hlog := Real.log_le_log (mul_pos ha (Real.exp_pos _)) (hRef T)
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  change Real.log a + -A * |T| ≤ Real.log ‖f c‖ at hlog
  have hN : (localZeroCount f T : ℝ) ≤ B*H := hn T
  have hsum : (localZeroCount f T : ℝ) / (d/H) ≤ B/d*H^2 := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith [mul_le_mul_of_nonneg_right hN hH'.le]
  have hgap : Real.log M - Real.log ‖f c‖ + localZeroCount f T * Real.log 4 ≤ L*H := by
    have hconst : Real.log M - Real.log a ≤ |Real.log M - Real.log a| * H :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hH)
    have hA' : A*|T| ≤ A*H := mul_le_mul_of_nonneg_left (by dsimp [H]; linarith) hA
    dsimp only [L]
    linarith [mul_le_mul_of_nonneg_right hN hlog4]
  have hH₂ : L*H ≤ L*H^2 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hH'.le (sub_nonneg.mpr hH)]) hL
  exact hdisk.trans (by change _ ≤ (B/d + 432*L)*H^2; nlinarith [hsum, hgap.trans hH₂])

end Proofs.Beal.ElevenWeilHorizontalLog
