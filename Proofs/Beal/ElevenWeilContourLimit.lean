module

public import Proofs.Beal.ElevenWeilRectPositive
public import Proofs.Beal.ElevenWeilCompletedLog
public import Proofs.Beal.ElevenWeilTestFourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The contributions of the two vertical sides of the completed contour -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilContourLimit

open NumberField Set Filter MeasureTheory Complex Real
open ElevenWeilStrip ElevenWeilCharacterZeros ElevenWeilRectPole ElevenWeilRectPositive
open ElevenWeilCompletedLog ElevenWeilTestFourier
open scoped NumberField Topology Interval

theorem transform_reflection (h : ℝ → ℝ) (T : ℝ) (s : ℂ) :
    compactTransform h T (1-s) = compactTransform h T s := by
  unfold compactTransform
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  unfold kernel
  rw [show (1-s-((1/2:ℝ):ℂ))*x = -((s-((1/2:ℝ):ℂ))*x) by push_cast; ring, Complex.cosh_neg]

private def ordinate (F : ℂ → ℂ) (y : ℝ) := F (2 + (y : ℂ)*I)

private theorem freq (F : ℂ → ℂ) (u : ℝ) :
    F (line 2 u) = ordinate F (-(2*π)*u) := by
  unfold line ordinate
  congr 1
  push_cast
  ring

/-- The frequency variable in Fourier inversion is minus the ordinate divided by 2π. -/
theorem frequency_integral (F : ℂ → ℂ) :
    (∫ u : ℝ, F (line 2 u)) = ((2*(π:ℂ))⁻¹) * ∫ y : ℝ, F (2+(y:ℂ)*I) := by
  simp_rw [freq]
  rw [Measure.integral_comp_mul_left, abs_inv, abs_neg, abs_of_pos (by positivity : 0 < 2*π)]
  simp [Complex.real_smul, ordinate]

/-- Upper and lower boundaries may approach infinity independently. The reflected left
vertical integral gives a second copy of the right one. -/
theorem normalized_contour_limit (F : ℂ → ℂ) (hsymm : ∀ z, F (1-z) = -F z)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hint : Integrable (fun u : ℝ => F (line 2 u)))
    (hbot : Tendsto (fun n => ∫ x : ℝ in (-1:ℝ)..2, F (x+(a n:ℂ)*I)) atTop (𝓝 0))
    (htop : Tendsto (fun n => ∫ x : ℝ in (-1:ℝ)..2, F (x+(b n:ℂ)*I)) atTop (𝓝 0)) :
    Tendsto (fun n => boundary (-1) 2 (a n) (b n) F / (2*π*I)) atTop
      (𝓝 (2 * ∫ u : ℝ, F (line 2 u))) := by
  have hr : Integrable (ordinate F) := by
    apply (integrable_comp_mul_left_iff _ (neg_ne_zero.mpr (by positivity : (2*π : ℝ) ≠ 0))).mp
    simpa only [freq] using hint
  have hleft (y : ℝ) : F (-1+(y:ℂ)*I) = -ordinate F (-y) := by
    rw [ordinate, ← hsymm]
    congr 1
    push_cast
    ring
  have hright := intervalIntegral_tendsto_integral hr ha hb
  have hother := intervalIntegral_tendsto_integral hr (tendsto_neg_atTop_atBot.comp hb) (tendsto_neg_atBot_atTop.comp ha)
  have hl (n : ℕ) : (∫ y : ℝ in a n..b n, F (-1+(y:ℂ)*I)) =
      -(∫ y : ℝ in -(b n).. -(a n), ordinate F y) := by
    simp_rw [hleft]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
  have ht := ((((hbot.sub htop).add (hright.const_mul I)).sub
    (hother.neg.const_mul I)).div_const (2*(π:ℂ)*I))
  convert ht using 1
  · funext n
    simp only [boundary, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, hl,
      Function.comp_apply]
    rfl
  · apply congrArg (fun z : ℂ => 𝓝 z)
    rw [frequency_integral]
    change 2 * ((2 * (π:ℂ))⁻¹ * ∫ y, ordinate F y) = _
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    ring

variable (K : Type*) [Field K] [NumberField K]
variable (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1)

def weightedLog (z : ℂ) := characterTest z * logDeriv (completed K χ hχ) z

/-- With the horizontal limits established, finite residue positivity passes to the
ordinary right-line integral, including the factor of two from the two edges. -/
theorem right_nonnegative {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hab : ∀ n, a n ≤ b n)
    (hz₁ : ∀ n (z : ℂ), z.im = a n → completed K χ hχ z ≠ 0)
    (hz₂ : ∀ n (z : ℂ), z.im = b n → completed K χ hχ z ≠ 0)
    (hint : Integrable (fun u : ℝ => weightedLog K χ hχ (line 2 u)))
    (hbot : Tendsto (fun n => ∫ x : ℝ in (-1:ℝ)..2, weightedLog K χ hχ (x+(a n:ℂ)*I)) atTop (𝓝 0))
    (htop : Tendsto (fun n => ∫ x : ℝ in (-1:ℝ)..2, weightedLog K χ hχ (x+(b n:ℂ)*I)) atTop (𝓝 0)) :
    0 ≤ (2 * ∫ u : ℝ, weightedLog K χ hχ (line 2 u)).re := by
  have hs (z : ℂ) : weightedLog K χ hχ (1-z) = -weightedLog K χ hχ z := by
    simp only [weightedLog, characterTest, transform_reflection, completed_logDeriv_reflection, mul_neg]
  have ht := normalized_contour_limit _ hs ha hb hint hbot htop
  exact ge_of_tendsto (continuous_re.continuousAt.tendsto.comp ht)
    (Eventually.of_forall fun n => rectangle_nonnegative K χ hχ (hab n) (hz₁ n) (hz₂ n))

end Proofs.Beal.ElevenWeilContourLimit
