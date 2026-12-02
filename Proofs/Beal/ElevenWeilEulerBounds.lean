module

public import Proofs.Beal.ElevenWeilEulerLog

/-! # Right-half-plane bounds for the arithmetic class-character L-series -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilEulerBounds

open NumberField ElevenWeilClassSeries ElevenWeilEulerLog
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute sum of the ordinary Euler logarithm at a real abscissa. -/
def logMajorant (χ : ClassGroup (𝓞 K) →* ℤˣ) (a : ℝ) : ℝ :=
  ∑' n, ‖LSeries.term (eulerCoeff χ) (a : ℂ) n‖

theorem eulerLog_norm_le (χ : ClassGroup (𝓞 K) →* ℤˣ) {a : ℝ} (ha : 1 < a)
    {s : ℂ} (hs : a ≤ s.re) : ‖LSeries (eulerCoeff χ) s‖ ≤ logMajorant χ a := by
  have hright := (eulerCoeff_summable χ (ha.trans_le hs)).norm
  have hleft := (eulerCoeff_summable χ (s := (a : ℂ)) ha).norm
  exact (norm_tsum_le_tsum_norm hright).trans (hright.tsum_le_tsum
    (LSeries.norm_term_le_of_re_le_re _ (s := (a : ℂ)) hs) hleft)

/-- Both bounds are independent of the height at every point of the closed half-plane. -/
theorem classLSeries_norm_bounds (χ : ClassGroup (𝓞 K) →* ℤˣ) {a : ℝ} (ha : 1 < a)
    {s : ℂ} (hs : a ≤ s.re) :
    Real.exp (-logMajorant χ a) ≤ ‖classLSeries K χ s‖ ∧
      ‖classLSeries K χ s‖ ≤ Real.exp (logMajorant χ a) := by
  have h := (Complex.abs_re_le_norm _).trans (eulerLog_norm_le χ ha hs)
  rw [classLSeries_eq_exp χ (ha.trans_le hs), Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1, Real.exp_le_exp.mpr (abs_le.mp h).2⟩

end Proofs.Beal.ElevenWeilEulerBounds
