module

public import Proofs.Beal.ElevenWeilShape
public import Proofs.Beal.ElevenWeilMoments
public import Proofs.Beal.ElevenWeilConstants
public import Proofs.Beal.ElevenWeilPrimeWeight
public import Proofs.Beal.ElevenSignedTail
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # The archimedean term for the compact test in signature (5, 10) -/

@[expose] public section

open MeasureTheory Set Real

namespace Proofs.Beal.ElevenWeilArchimedean

open ElevenWeilAutocorrelation ElevenWeilShape ElevenWeilMoments

private theorem continuous_scaledKernel (B : ℝ) : Continuous (scaledKernel B) := by
  have hb : HasCompactSupport bump := HasCompactSupport.intro isCompact_Icc
    (fun x (hx : x ∉ Icc (-1 : ℝ) 1) => by simp [bump, hx])
  exact continuous_const.mul ((continuous_autocorrelation continuous_bump hb).comp
    (continuous_id.div_const B))

/-- Integrate the quadratic loss bound against a nonnegative weight with a finite
second moment. The singular endpoint at zero is outside the integration domain. -/
private theorem loss_moment {B : ℝ} (hB : 0 < B) {g : ℝ → ℝ} (hg : Measurable g)
    (hpos : ∀ x, 0 < x → 0 ≤ g x)
    (hint : IntegrableOn (fun x : ℝ => x^2 / g x) (Ioi 0)) :
    IntegrableOn (fun x : ℝ => (1 - scaledKernel B x) / g x) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, (1 - scaledKernel B x) / g x) ≤
      π^2/(6*B^2) * ∫ x : ℝ in Ioi 0, x^2 / g x := by
  have hmajor (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      (1 - scaledKernel B x) / g x ≤ π^2/(6*B^2) * (x^2 / g x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (scaledKernel_loss hB (le_of_lt hx)).2 (hpos x hx)
  have hscaled := hint.const_mul (π^2/(6*B^2))
  have hmeas : Measurable (fun x : ℝ => (1 - scaledKernel B x) / g x) :=
    (measurable_const.sub (continuous_scaledKernel B).measurable).div hg
  have hi : IntegrableOn (fun x : ℝ => (1 - scaledKernel B x) / g x) (Ioi 0) := by
    refine hscaled.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (scaledKernel_loss hB (le_of_lt hx)).1 (hpos x hx))]
    exact hmajor x hx
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_mono_on hi hscaled measurableSet_Ioi hmajor

/-- B13's explicit-formula archimedean integral for five real places and total degree 25. -/
noncomputable def archTerm (B : ℝ) : ℝ :=
  25 * (Real.eulerMascheroniConstant + log (4*π)) + 5 -
    5 * (∫ x : ℝ in Ioi 0, (1 - scaledKernel B x) / (2 * cosh (x/2)^2)) -
    25 * (∫ x : ℝ in Ioi 0, (1 - scaledKernel B x) / sinh x)

theorem cosh_loss {B : ℝ} (hB : 0 < B) :
    IntegrableOn (fun x : ℝ => (1 - scaledKernel B x) / (2*cosh (x/2)^2)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, (1 - scaledKernel B x) / (2*cosh (x/2)^2)) ≤
      π^2/(6*B^2) * (31/9) := by
  obtain ⟨hi, h⟩ := loss_moment hB (g := fun x => 2 * cosh (x/2)^2)
    (by fun_prop) (fun x _ => by positivity) cosh_moment_integrable
  exact ⟨hi, h.trans (mul_le_mul_of_nonneg_left cosh_moment_le (by positivity))⟩

theorem sinh_loss {B : ℝ} (hB : 0 < B) :
    IntegrableOn (fun x : ℝ => (1 - scaledKernel B x) / sinh x) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, (1 - scaledKernel B x) / sinh x) ≤
      π^2/(6*B^2) * (14243/3375) := by
  obtain ⟨hi, h⟩ := loss_moment hB (g := sinh)
    continuous_sinh.measurable (fun _ hx => (sinh_pos_iff.mpr hx).le) sinh_moment_integrable
  exact ⟨hi, h.trans (mul_le_mul_of_nonneg_left sinh_moment_le (by positivity))⟩

theorem archTerm_lower {B : ℝ} (hB : 0 < B) :
    25 * (Real.eulerMascheroniConstant + log (4*π)) + 5 -
      π^2/(6*B^2) * (5*(31/9) + 25*(14243/3375)) ≤ archTerm B := by
  unfold archTerm
  linarith only [(cosh_loss hB).2, (sinh_loss hB).2]

/-- Rational lower endpoint for the actual archimedean integrals in the B15 test. -/
theorem b15_archTerm_lower : (81.343 : ℝ) ≤ archTerm b15Width :=
  ElevenWeilConstants.archimedean_lower.trans
    (archTerm_lower (B := b15Width) (by norm_num [b15Width]))

open ElevenClassCharacterTest ElevenWeilInterface ElevenWeilPrimeWeight ElevenSignedTail
open scoped NumberField

/-- The signed head/tail certificate now needs only its two finite bounds and a
rational margin. The archimedean and discriminant bounds are supplied here. -/
theorem characterGap_of_b15_bounds {Y : ℕ} {H T : ℝ}
    (head : H ≤ headSum ElevenSelmerField 58952625459 (primeWeight b15Width) Y)
    (tail : ∀ χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ, χ ≠ 1 →
      (∀ v, primeNorm v ≤ Y → χ (primeClass v) = 1) →
      -signedTail 58952625459 (primeWeight b15Width) Y χ ≤ T)
    (margin : (102.057 : ℝ) < 81.343 + H - T) :
    ElevenSplitPrimeSigns.CharacterGap ElevenSelmerField 58952625459
      (primeWeight b15Width) (archTerm b15Width) Y := by
  apply characterGap_of_certificate elevenSelmerField_discr_le head tail
  have hd : log ((2^20 * 5^25 * 11^20 : ℕ) : ℝ) ≤ 102.057 := by
    rw [show ((2^20 * 5^25 * 11^20 : ℕ) : ℝ) = (2 : ℝ)^20 * 5^25 * 11^20 by norm_num]
    exact ElevenWeilConstants.discriminant_log_upper
  exact hd.trans_lt (margin.trans_le
    (sub_le_sub_right (add_le_add b15_archTerm_lower (le_refl H)) T))

end Proofs.Beal.ElevenWeilArchimedean
