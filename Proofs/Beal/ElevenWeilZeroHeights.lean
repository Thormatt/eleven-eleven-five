module

public import Proofs.Beal.ElevenWeilCharacterJensen
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Horizontal lines with quantitative separation from the zeros -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilZeroHeights

open Complex Set NumberField
open ElevenWeilCharacterJensen ElevenWeilCharacterZeros
open scoped NumberField

/-- From N prescribed ordinates, one of the N+1 equally spaced candidates in a unit
interval has distance at least half the spacing. Coincident ordinates are allowed. -/
theorem finite_separated_height {ι : Type*} (S : Finset ι) (y : ι → ℝ) (T : ℝ) :
    ∃ t ∈ Icc T (T+1), ∀ z ∈ S, 1 / (2*((S.card : ℝ)+1)) ≤ |t - y z| := by
  classical
  let k : ℝ := (S.card : ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  have hgrid : ∃ i : Fin (S.card+1), ∀ z ∈ S,
      1/2 ≤ |(i.val : ℝ) - (y z-T)*k| := by
    by_contra! hall
    choose b hb hclose using hall
    let f : Fin (S.card+1) → ↥S := fun i => ⟨b i, hb i⟩
    obtain ⟨i, j, hij, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hbij : b i = b j := congrArg Subtype.val hsame
    have hi := abs_lt.mp (hclose i)
    have hj := abs_lt.mp (hclose j)
    rw [hbij] at hi
    apply hij
    apply Fin.ext
    have h₁ : (i.val : ℝ) < j.val + 1 := by linarith [hi.2, hj.1]
    have h₂ : (j.val : ℝ) < i.val + 1 := by linarith [hj.2, hi.1]
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h₁))
      (Nat.lt_succ_iff.mp (by exact_mod_cast h₂))
  obtain ⟨i, hi⟩ := hgrid
  have hik : (i.val : ℝ)/k ≤ 1 := (div_le_one hk).2 (le_of_lt (by dsimp [k]; exact_mod_cast i.isLt))
  refine ⟨T+(i.val : ℝ)/k, ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hk.le),
    by linarith⟩, fun z hz => ?_⟩
  have h := hi z hz
  have heq : (T + (i.val : ℝ)/k - y z)*k = (i.val : ℝ) - (y z - T)*k := by
    field_simp [hk.ne']
    ring
  rw [← heq, abs_mul, abs_of_pos hk] at h
  change 1/(2*k) ≤ _
  apply (div_le_iff₀ (mul_pos (by norm_num) hk)).2
  linarith

/-- Turn a linear local count into a line separation estimate for any set of points.
Only ordinates within three of the centre need to be listed. -/
theorem separated_height_of_local_count (Z : Set ℂ) (zeros : ℝ → Finset ℂ)
    {B : ℝ} (hcount : ∀ T, ((zeros T).card : ℝ) ≤ B*(1+|T|))
    (hmem : ∀ {T : ℝ} {ρ : ℂ}, ρ ∈ Z → |ρ.im-T| ≤ 3 → ρ ∈ zeros T) :
    ∀ T : ℝ, ∃ t ∈ Icc T (T+1), ∀ ρ ∈ Z, 1/(2*(B+1))/(1+|T|) ≤ |t - ρ.im| := by
  intro T
  let S := zeros T
  obtain ⟨t, ht, hsep⟩ := finite_separated_height S Complex.im T
  have hstep : 1/(2*(B+1))/(1+|T|) ≤ 1/(2*((S.card : ℝ)+1)) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hc : (S.card : ℝ) ≤ B*(1+|T|) := hcount T
    nlinarith [abs_nonneg T]
  refine ⟨t, ht, fun ρ hρ => hstep.trans ?_⟩
  by_cases hwin : |ρ.im-T| ≤ 3
  · exact hsep ρ (hmem hρ hwin)
  · have haway : 1 ≤ |t-ρ.im| := by
      by_contra! hnear
      apply hwin
      apply abs_le.mpr
      have h := abs_lt.mp hnear
      constructor <;> linarith [ht.1, ht.2, h.1, h.2]
    apply le_trans _ haway
    apply (div_le_one (by positivity : 0 < 2*((S.card : ℝ)+1))).2
    linarith [Nat.cast_nonneg (α := ℝ) S.card]

/-- A constant independent of T works on each unit interval, including negative heights. -/
theorem character_separated_height (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) :
    ∃ c > 0, ∀ T : ℝ, ∃ t ∈ Icc T (T+1), ∀ ρ : ℂ, completed K χ hχ ρ = 0 →
      c/(1+|T|) ≤ |t - ρ.im| := by
  obtain ⟨B, hB, hcount⟩ := character_local_zero_count K χ hχ
  refine ⟨1/(2*(B+1)), by positivity, ?_⟩
  apply separated_height_of_local_count {ρ | completed K χ hχ ρ = 0}
    (localZeros (completed K χ hχ)) _ (fun hz ht => character_zero_mem K χ hχ hz ht)
  intro T
  apply le_trans _ (hcount T)
  exact_mod_cast card_localZeros_le (entire K χ hχ) T

/-- The whole horizontal line at the chosen height has the same separation from every
zero in the complex plane. -/
theorem character_separated_line (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) :
    ∃ c > 0, ∀ T : ℝ, ∃ t ∈ Icc T (T+1), ∀ z ρ : ℂ, z.im = t →
      completed K χ hχ ρ = 0 → c/(1+|T|) ≤ ‖z-ρ‖ := by
  obtain ⟨c, hc, h⟩ := character_separated_height K χ hχ
  refine ⟨c, hc, fun T => ?_⟩
  obtain ⟨t, ht, hsep⟩ := h T
  refine ⟨t, ht, fun z ρ hz hρ => (hsep ρ hρ).trans ?_⟩
  simpa only [sub_im, hz] using abs_im_le_norm (z-ρ)

end Proofs.Beal.ElevenWeilZeroHeights
