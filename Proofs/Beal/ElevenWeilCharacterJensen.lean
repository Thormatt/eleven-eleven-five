module

public import Proofs.Beal.ElevenWeilCharacterZeros
public import Proofs.Beal.ElevenWeilCharacterStrip
public import Mathlib.Analysis.Complex.JensenFormula

/-! # A height-uniform local zero count for ordinary class characters -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilCharacterJensen

open Complex NumberField Metric Set MeromorphicOn
open ElevenWeilCharacterZeros ElevenWeilCharacterStrip ElevenWeilCharacterPair ElevenWeilRadialMeasure
open scoped NumberField

/-- The centre of the Jensen discs at height t. -/
def referencePoint (t : ℝ) : ℂ := (t : ℂ) * I + 2

/-- Sum of orders of the zeros in the closed disc of radius four, including its boundary. -/
def localZeroCount (f : ℂ → ℂ) (t : ℝ) : ℤ :=
  ∑ᶠ z, divisor f (closedBall (referencePoint t) 4) z

/-- The finite support of the local zero divisor. -/
def localZeros (f : ℂ → ℂ) (t : ℝ) : Finset ℂ :=
  ((divisor f (closedBall (referencePoint t) 4)).finiteSupport (isCompact_closedBall ..)).toFinset

/-- For a nonzero analytic function the finite set contains precisely the zeros in the
closed disc. A nonzero value at the centre witnesses nonvanishing as a function. -/
theorem mem_localZeros_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t : ℝ}
    (hc : f (referencePoint t) ≠ 0) (z : ℂ) :
    z ∈ localZeros f t ↔ z ∈ closedBall (referencePoint t) 4 ∧ f z = 0 := by
  let S := closedBall (referencePoint t) 4
  have ha : AnalyticOnNhd ℂ f S := fun w _ => hf.analyticAt w
  have hcS : referencePoint t ∈ S := mem_closedBall_self (by norm_num)
  have hc₀ : meromorphicOrderAt f (referencePoint t) = 0 :=
    (hf.analyticAt _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hc
  have hfin (w : S) : meromorphicOrderAt f w ≠ ⊤ :=
    ha.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected hcS w.2 (by simp [hc₀])
  rw [localZeros, Set.Finite.mem_toFinset]
  change z ∈ Function.support (divisor f S) ↔ _
  rw [← ha.meromorphicNFOn.zero_set_eq_divisor_support hfin]
  rfl

/-- Each element of the finite zero set contributes at least one to the analytic divisor. -/
theorem card_localZeros_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℝ) :
    ((localZeros f t).card : ℤ) ≤ localZeroCount f t := by
  classical
  let S := closedBall (referencePoint t) 4
  let D := divisor f S
  have ha : AnalyticOnNhd ℂ f S := fun w _ => hf.analyticAt w
  have hfin := D.finiteSupport (isCompact_closedBall ..)
  change (hfin.toFinset.card : ℤ) ≤ ∑ᶠ z, D z
  rw [finsum_eq_sum _ hfin]
  calc
    (hfin.toFinset.card : ℤ) = ∑ _z ∈ hfin.toFinset, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun z hz => by
      have hn : D z ≠ 0 := hfin.mem_toFinset.mp hz
      have hnn : 0 ≤ D z := ha.divisor_nonneg z
      omega

/-- The radius-four disc covers the full critical strip for three units above and below
its centre height. -/
theorem strip_window_subset {t : ℝ} {z : ℂ} (ha : 0 ≤ z.re) (hb : z.re ≤ 1)
    (ht : |z.im - t| ≤ 3) : z ∈ closedBall (referencePoint t) 4 := by
  rw [mem_closedBall, dist_eq_norm, norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
  have hr : (z.re-2)^2 ≤ (2:ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
  have hi := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  rw [sub_re, sub_im, show (referencePoint t).re = 2 by simp [referencePoint],
    show (referencePoint t).im = t by simp [referencePoint]]
  exact ⟨by norm_num, by linarith⟩

/-- Jensen's bound with an exponential reference estimate on the centre line and a
uniform bound on the real strip containing the outer circles. -/
theorem localZeroCount_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M c A : ℝ} (hM : 1 ≤ M) (hc : 0 < c)
    (hstrip : ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 → ‖f z‖ ≤ M)
    (href : ∀ t : ℝ, c * Real.exp (-A * |t|) ≤ ‖f (referencePoint t)‖) (t : ℝ) :
    (localZeroCount f t : ℝ) ≤ (Real.log M - Real.log c + A * |t|) / Real.log 2 := by
  have hnorm : 0 < ‖f (referencePoint t)‖ := (mul_pos hc (Real.exp_pos _)).trans_le (href t)
  have hcirc (z : ℂ) (hz : z ∈ sphere (referencePoint t) |(8 : ℝ)|) : ‖f z‖ ≤ M := by
    have hd : ‖z - referencePoint t‖ = 8 := by simpa [mem_sphere, dist_eq_norm] using hz
    have hre : (referencePoint t).re = 2 := by simp [referencePoint]
    have hab := (abs_re_le_norm (z - referencePoint t)).trans hd.le
    rw [sub_re, hre, abs_le] at hab
    exact hstrip z (by linarith [hab.1]) (by linarith [hab.2])
  have han : AnalyticOnNhd ℂ f (closedBall (referencePoint t) |(8 : ℝ)|) :=
    fun z _ => hf.analyticAt z
  have hj := han.sum_divisor_le (r := (4 : ℝ)) (R := (8 : ℝ)) (by norm_num) (by norm_num)
    hM (norm_pos_iff.mp hnorm) hcirc
  have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (href t)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  calc
    (localZeroCount f t : ℝ) ≤ Real.log (M / ‖f (referencePoint t)‖) / Real.log 2 := by
      rw [show |(4 : ℝ)| = 4 by norm_num, show (8 : ℝ)/4 = 2 by norm_num] at hj
      exact hj
    _ ≤ _ := by
      rw [Real.log_div (zero_lt_one.trans_le hM).ne' hnorm.ne']
      exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

/-- A single constant works for all positive and negative heights. -/
theorem exists_linear_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M c A : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hA : 0 ≤ A)
    (hstrip : ∀ z : ℂ, -6 ≤ z.re → z.re ≤ 10 → ‖f z‖ ≤ M)
    (href : ∀ t : ℝ, c * Real.exp (-A * |t|) ≤ ‖f (referencePoint t)‖) :
    ∃ B > 0, ∀ t : ℝ, (localZeroCount f t : ℝ) ≤ B * (1 + |t|) := by
  let u := Real.log M - Real.log c
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(|u| + A + 1) / Real.log 2, div_pos (by positivity) hl, fun t => ?_⟩
  apply (localZeroCount_le hf hM hc hstrip href t).trans
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  change u + A * |t| ≤ _
  nlinarith [le_abs_self u, abs_nonneg u, abs_nonneg t, mul_nonneg (abs_nonneg u) (abs_nonneg t)]

/-- The genuine entire completion of every nontrivial sign character has at most
B(1+|t|) zeros, counted with multiplicity, within distance four of 2+it. -/
theorem character_local_zero_count (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) :
    ∃ B > 0, ∀ t : ℝ, (localZeroCount (completed K χ hχ) t : ℝ) ≤ B * (1 + |t|) := by
  obtain ⟨c, hc, A, hA, href⟩ := exists_reference_lower K χ hχ
  let P := characterPair K χ hχ
  let d : ℝ := Module.finrank ℚ K
  let M := ‖(radialJacobian K : ℂ)‖ * (endpointMass P (d * -6) + endpointMass P (d * 10))
  apply exists_linear_bound (entire K χ hχ) (M := max 1 M) (le_max_left _ _) hc hA _ href
  intro z hz₁ hz₂
  apply le_trans _ (le_max_right 1 M)
  rw [completed, norm_mul]
  exact mul_le_mul_of_nonneg_left (character_strip_bound K χ hχ hz₁ hz₂) (norm_nonneg _)

/-- Every zero at height within three of t belongs to the finite set used by the bound. -/
theorem character_zero_mem (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) {t : ℝ} {z : ℂ}
    (hz : completed K χ hχ z = 0) (ht : |z.im - t| ≤ 3) :
    z ∈ localZeros (completed K χ hχ) t := by
  have hn : completed K χ hχ (referencePoint t) ≠ 0 :=
    nonzero_right K χ hχ (by norm_num [referencePoint])
  obtain ⟨ha, hb⟩ := zero_in_strip K χ hχ hz
  exact (mem_localZeros_iff (entire K χ hχ) hn z).2 ⟨strip_window_subset ha hb ht, hz⟩

end Proofs.Beal.ElevenWeilCharacterJensen
