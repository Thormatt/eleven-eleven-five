module

public import Proofs.Beal.ElevenWeilCharacterPair

/-! # Uniform bounds on vertical strips for the signed ideal-class Mellin transform -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilCharacterStrip

open MeasureTheory Set NumberField Complex ElevenWeilCharacterPair
open scoped NumberField

/-- Positive Mellin integrand at a real endpoint of a vertical strip. -/
def massIntegrand (P : WeakFEPair ℂ) (a t : ℝ) : ℝ := t^(a-1) * ‖P.f t‖

def endpointMass (P : WeakFEPair ℂ) (a : ℝ) : ℝ := ∫ t in Ioi 0, massIntegrand P a t

private theorem norm_kernel (P : WeakFEPair ℂ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ)^(s-1) • P.f t‖ = massIntegrand P s.re t := by
  simp only [massIntegrand, norm_smul, norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]

/-- Every endpoint integral in the bound is absolutely convergent, including negative endpoints. -/
theorem integrableOn_mass (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (a : ℝ) :
    IntegrableOn (massIntegrand P a) (Ioi 0) := by
  have h := (hP.hasMellin (a : ℂ)).1
  unfold MellinConvergent at h
  apply h.norm.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  exact norm_kernel P (a : ℂ) ht

/-- The two endpoint moments bound the strong Mellin transform independently of height. -/
theorem strip_bound (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) {a b : ℝ} {s : ℂ}
    (ha : a ≤ s.re) (hb : s.re ≤ b) : ‖P.Λ s‖ ≤ endpointMass P a + endpointMass P b := by
  have hsint : IntegrableOn (fun t : ℝ => (t : ℂ)^(s-1) • P.f t) (Ioi 0) := (hP.hasMellin s).1
  rw [← (hP.hasMellin s).2]
  calc
    ‖mellin P.f s‖ ≤ ∫ t in Ioi (0:ℝ), ‖(t : ℂ)^(s-1) • P.f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0:ℝ), massIntegrand P a t + massIntegrand P b t := by
      apply integral_mono_ae hsint.norm ((integrableOn_mass P hP a).add (integrableOn_mass P hP b))
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      have ht0 : 0 < t := ht
      rw [norm_kernel P s ht0]
      simp only [Pi.add_apply, massIntegrand]
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rcases le_total t 1 with hl | hu
      · exact (Real.rpow_le_rpow_of_exponent_ge ht0 hl (sub_le_sub_right ha 1)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg ht0.le _))
      · exact (Real.rpow_le_rpow_of_exponent_le hu (sub_le_sub_right hb 1)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg ht0.le _))
    _ = _ := integral_add (integrableOn_mass P hP a) (integrableOn_mass P hP b)

/-- The signed transform in the zeta variable acquires the degree factor on both endpoint
exponents, while the bound stays independent of the imaginary part. -/
theorem character_strip_bound (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) {a b : ℝ} {s : ℂ}
    (ha : a ≤ s.re) (hb : s.re ≤ b) :
    ‖(characterPair K χ hχ).Λ ((Module.finrank ℚ K : ℂ)*s)‖ ≤
      endpointMass (characterPair K χ hχ) ((Module.finrank ℚ K : ℝ)*a) +
      endpointMass (characterPair K χ hχ) ((Module.finrank ℚ K : ℝ)*b) := by
  have hd : 0 ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hr : ((Module.finrank ℚ K : ℂ)*s).re = (Module.finrank ℚ K : ℝ)*s.re := by
    simp [Complex.mul_re]
  apply strip_bound _ (characterPair_strong K χ hχ)
  · rw [hr]; exact mul_le_mul_of_nonneg_left ha hd
  · rw [hr]; exact mul_le_mul_of_nonneg_left hb hd

end Proofs.Beal.ElevenWeilCharacterStrip
