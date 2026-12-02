module

public import Proofs.Beal.ElevenWeilRectResidues
public import Proofs.Beal.ElevenWeilZeroHeights
public import Proofs.Beal.ElevenWeilTestSmooth

/-! # Nonnegative finite contours for the actual compact sign-character test -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilRectPositive

open Complex NumberField Filter Set MeromorphicOn
open ElevenWeilCharacterZeros ElevenWeilZeroHeights ElevenWeilRectResidues ElevenWeilRectPole
open ElevenWeilStrip ElevenWeilAutocorrelation ElevenWeilTestSmooth
open scoped NumberField ComplexOrder

/-- The exact B15 test, expressed in the zeta variable. -/
def characterTest := compactTransform (scaledKernel b15Width) (2*b15Width)

variable (K : Type*) [Field K] [NumberField K]
variable (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1)

/-- The finite rectangle contains all its enclosed zeros, and each contributes a nonnegative
real part after the residue normalization. -/
theorem rectangle_nonnegative {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ z : ℂ, z.im = a → completed K χ hχ z ≠ 0)
    (hb : ∀ z : ℂ, z.im = b → completed K χ hχ z ≠ 0) :
    0 ≤ (boundary (-1) 2 a b (fun z => characterTest z * logDeriv (completed K χ hχ) z) /
      (2 * Real.pi * I)).re := by
  classical
  let F := completed K χ hχ
  let D := Icc (-1 : ℝ) 2 ×ℂ Icc a b
  let S := ((divisor F D).finiteSupport (isCompact_Icc.reProdIm isCompact_Icc)).toFinset
  have hd := entire K χ hχ
  have hwhole : AnalyticOnNhd ℂ F univ := fun z _ => hd.analyticAt z
  have hD : AnalyticOnNhd ℂ F D := fun z _ => hd.analyticAt z
  have h2 : F 2 ≠ 0 := nonzero_right K χ hχ (by norm_num)
  have hfina (z : ℂ) : analyticOrderAt F z ≠ ⊤ :=
    hwhole.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ (2:ℂ))
      (mem_univ z) (by rw [(hd.analyticAt _).analyticOrderAt_eq_zero.mpr h2]; simp)
  have hfinm (z : D) : meromorphicOrderAt F z ≠ ⊤ :=
    hwhole.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (2:ℂ)) (mem_univ (z:ℂ))
      (by rw [(hd.analyticAt _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h2]; simp)
  have hmem (z : ℂ) : z ∈ S ↔ z ∈ D ∧ F z = 0 := by
    rw [Set.Finite.mem_toFinset]
    change z ∈ Function.support (divisor F D) ↔ _
    rw [← hD.meromorphicNFOn.zero_set_eq_divisor_support hfinm]
    rfl
  have ht : Differentiable ℂ characterTest :=
    compactTransform_differentiable (scaledKernel_contDiff_four _).continuous _
  have hsid (z : ℂ) (hz : z ∈ S) : -1 < z.re ∧ z.re < 2 ∧ a < z.im ∧ z.im < b := by
    obtain ⟨hm,hz0⟩ := (hmem z).mp hz
    obtain ⟨h₀,h₁⟩ := zero_in_strip K χ hχ hz0
    exact ⟨by linarith, by linarith, lt_of_le_of_ne hm.2.1 (fun he => ha z he.symm hz0),
      lt_of_le_of_ne hm.2.2 (fun he => hb z he hz0)⟩
  rw [weighted_zero_sum (by norm_num : (-1:ℝ) ≤ 2) hab S (fun z => hd.analyticAt z)
    (fun z => ht.analyticAt z) hsid (fun z hz hz0 => (hmem z).mpr ⟨hz,hz0⟩)
    (fun z _ => hfina z), mul_div_cancel_left₀ _ (by simp [Real.pi_ne_zero]), re_sum]
  apply Finset.sum_nonneg
  intro z hz
  have hstrip := zero_in_strip K χ hχ ((hmem z).mp hz).2
  have htest := b15_compactTransform_re_nonneg (s := z) hstrip
  simpa [mul_re, characterTest] using
    (mul_nonneg (Nat.cast_nonneg (analyticOrderNatAt F z) : (0:ℝ) ≤ _) htest)

/-- There are such nonnegative contours at arbitrarily large heights in both directions. -/
theorem arbitrarily_high_rectangles (T : ℝ) (hT : 0 ≤ T) :
    ∃ a ∈ Icc (-T-1) (-T), ∃ b ∈ Icc T (T+1),
      0 ≤ (boundary (-1) 2 a b (fun z => characterTest z * logDeriv (completed K χ hχ) z) /
        (2 * Real.pi * I)).re := by
  obtain ⟨c,hc,h⟩ := character_separated_height K χ hχ
  have hzfree (x y : ℝ) (hxy : ∀ z : ℂ, completed K χ hχ z = 0 → c/(1+|x|) ≤ |y-z.im|) :
      ∀ z : ℂ, z.im = y → completed K χ hχ z ≠ 0 := by
    intro z him hz
    have hle := hxy z hz
    rw [him, sub_self, abs_zero] at hle
    exact (by positivity : 0 < c/(1+|x|)).not_ge hle
  obtain ⟨a,ha,ha'⟩ := h (-T-1)
  obtain ⟨b,hb,hb'⟩ := h T
  rw [sub_add_cancel] at ha
  exact ⟨a,ha,b,hb,rectangle_nonnegative K χ hχ (by linarith [ha.2,hb.1])
    (hzfree _ _ ha') (hzfree _ _ hb')⟩

end Proofs.Beal.ElevenWeilRectPositive
