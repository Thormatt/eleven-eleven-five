module

public import Proofs.Beal.ElevenWeilTestDecay
public import Proofs.Beal.ElevenWeilHorizontalLog
public import Proofs.Beal.ElevenWeilRectPositive
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Order.Filter.AtTopBot.Group

/-! # Vanishing of the horizontal sides of the explicit-formula contour -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilHorizontalDecay

open Set Real Filter Complex MeasureTheory
open ElevenWeilTestDecay ElevenWeilTestFourier ElevenWeilStrip ElevenWeilAutocorrelation
open scoped Topology Interval NumberField

/-- The two real-ordinate integrals use the same left-to-right parametrization as the rectangle. -/
def horizontal (H f : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ in (-1 : ℝ)..2, H (x+t*I) * logDeriv f (x+t*I)

/-- An expanding sequence of rectangles with zero-free horizontal edges of vanishing integral. -/
structure ExpandingPair (f H : ℂ → ℂ) where
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  lower_tendsto : Tendsto lower atTop atBot
  upper_tendsto : Tendsto upper atTop atTop
  ordered : ∀ n, lower n ≤ upper n
  lower_zero_free : ∀ n (z : ℂ), z.im = lower n → f z ≠ 0
  upper_zero_free : ∀ n (z : ℂ), z.im = upper n → f z ≠ 0
  lower_integral : Tendsto (fun n => horizontal H f (lower n)) atTop (𝓝 0)
  upper_integral : Tendsto (fun n => horizontal H f (upper n)) atTop (𝓝 0)

/-- Convert frequency decay into a bound for the actual imaginary part. -/
private theorem transform_power {B : ℝ} (hB : 0 < B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Icc (-1 : ℝ) 2, ∀ t : ℝ,
      |t|^4 * ‖compactTransform (scaledKernel B) (2*B) (x+t*I)‖ ≤ A := by
  obtain ⟨C,hC⟩ := uniform_fourth_order hB
  refine ⟨(2*π)^4 * |C|, by positivity, fun x hx t => ?_⟩
  have he : line x (-(t/(2*π))) = (x : ℂ) + t*I := by
    unfold line
    rw [show 2*π*(-(t/(2*π))) = -t by field_simp, Complex.ofReal_neg]
    ring
  have h := hC x hx (-(t/(2*π)))
  rw [he, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2*π), div_pow] at h
  let N := ‖compactTransform (scaledKernel B) (2*B) (x+t*I)‖
  have hN : 0 ≤ N := norm_nonneg _
  change (1 + |t|^4/(2*π)^4)*N ≤ C at h
  have h' : (|t|^4*N)/(2*π)^4 ≤ |C| := by
    rw [mul_div_right_comm]
    exact le_trans (by nlinarith : (|t|^4/(2*π)^4)*N ≤ (1+|t|^4/(2*π)^4)*N) (h.trans (le_abs_self C))
  simpa only [mul_comm ((2*π)^4)] using (div_le_iff₀ (by positivity : 0 < (2*π)^4)).mp h'

/-- Bounding the entire length-three interval costs only the factor three. -/
private theorem horizontal_bound {f H : ℂ → ℂ} {A D m T t : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hm : 0 < m) (ht : m ≤ |t|) (hT : 1+|T| ≤ 3*m)
    (hH : ∀ x ∈ Icc (-1 : ℝ) 2, |t|^4 * ‖H (x+t*I)‖ ≤ A)
    (hf : ∀ x ∈ Icc (-1 : ℝ) 2, ‖logDeriv f (x+t*I)‖ ≤ D*(1+|T|)^2) :
    ‖horizontal H f t‖ ≤ (27*A*D)/m^2 := by
  have h (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 2) :
      ‖H (x+t*I)*logDeriv f (x+t*I)‖ ≤ 9*A*D/m^2 := by
    have h₁ : ‖H (x+t*I)‖ ≤ A/m^4 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le ht 4) (norm_nonneg _)).trans (hH x hx)
    have h₂ : ‖logDeriv f (x+t*I)‖ ≤ D*(3*m)^2 :=
      (hf x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 2) hD)
    rw [norm_mul]
    calc
      _ ≤ (A/m^4)*(D*(3*m)^2) := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => h x (by rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 2)] at hx; exact ⟨hx.1.le,hx.2⟩))
  change ‖horizontal H f t‖ ≤ (9*A*D/m^2)*|(2:ℝ)-(-1)| at hi
  calc
    _ ≤ _ := hi
    _ = _ := by norm_num; ring

/-- The upper and lower edges can be chosen separately from any good ordinate in each unit interval. -/
theorem pair_of_horizontal_estimates {B : ℝ} (hB : 0 < B) (f : ℂ → ℂ)
    (hgood : ∃ d > (0 : ℝ), ∃ D > (0 : ℝ), ∀ T : ℝ, ∃ t ∈ Icc T (T+1),
      (∀ ρ : ℂ, f ρ = 0 → d/(1+|T|) ≤ |t-ρ.im|) ∧
      (∀ x ∈ Icc (-1 : ℝ) 2, ‖logDeriv f (x+t*I)‖ ≤ D*(1+|T|)^2)) :
    Nonempty (ExpandingPair f (compactTransform (scaledKernel B) (2*B))) := by
  obtain ⟨d,hd,D,hD,h⟩ := hgood
  choose t ht hsep hlog using h
  obtain ⟨A,hA,hH⟩ := transform_power hB
  let lower (n : ℕ) := t (-(n : ℝ)-2)
  let upper (n : ℕ) := t ((n : ℝ)+1)
  have hlo (n : ℕ) : lower n ≤ -(n : ℝ)-1 := by
    dsimp only [lower]
    linarith [(ht (-(n : ℝ)-2)).2]
  have hhi (n : ℕ) : (n : ℝ)+1 ≤ upper n := (ht _).1
  have hnz (T : ℝ) (z : ℂ) (hz : z.im = t T) (hzero : f z = 0) : False := by
    have hs := hsep T z hzero
    rw [hz, sub_self, abs_zero] at hs
    exact (not_le_of_gt (by positivity)) hs
  have hsmall (s S : ℕ → ℝ) (hs : ∀ n : ℕ, (n : ℝ)+1 ≤ |s n|)
      (hS : ∀ n, 1 + |S n| ≤ 3*((n : ℝ)+1)) (he : ∀ n, s n = t (S n)) :
      Tendsto (fun n => horizontal (compactTransform (scaledKernel B) (2*B)) f (s n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n : ℕ => horizontal_bound (f := f) (T := S n) hA hD.le (by positivity) (hs n) (hS n)
      (fun x hx => hH x hx (s n)) (by rw [he n]; exact hlog (S n)))
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_one_div] using
      hlim.const_mul (27*A*D)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨⟨lower, upper, ?_, ?_, ?_, fun n => hnz _, fun n => hnz _, ?_, ?_⟩⟩
  · exact tendsto_atBot_mono (show ∀ n : ℕ, lower n ≤ -(n : ℝ) from fun n => by linarith [hlo n])
      (tendsto_neg_atTop_atBot.comp hnat)
  · exact tendsto_atTop_mono (show ∀ n : ℕ, (n : ℝ) ≤ upper n from fun n => by linarith [hhi n])
      hnat
  · intro n
    linarith [hlo n, hhi n, Nat.cast_nonneg (α := ℝ) n]
  · apply hsmall lower (fun n => -(n : ℝ)-2) _ _ (fun _ => rfl)
    · intro n
      linarith [neg_le_abs (lower n), hlo n]
    · intro n
      rw [abs_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · apply hsmall upper (fun n => (n : ℝ)+1) _ _ (fun _ => rfl)
    · exact fun n => (hhi n).trans (le_abs_self _)
    · intro n
      rw [abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For the completed nontrivial signed class character the required good heights exist. -/
theorem character_pair (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) :
    Nonempty (ExpandingPair (ElevenWeilCharacterZeros.completed K χ hχ)
      ElevenWeilRectPositive.characterTest) :=
  pair_of_horizontal_estimates (B := b15Width) (by norm_num [b15Width]) _
    (ElevenWeilHorizontalLog.character_horizontal_log K χ hχ)

end Proofs.Beal.ElevenWeilHorizontalDecay
