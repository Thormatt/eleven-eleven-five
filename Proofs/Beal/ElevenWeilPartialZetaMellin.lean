module

public import Proofs.Beal.ElevenWeilLogMellin
public import Proofs.Beal.ElevenWeilIntegralTheta
public import Proofs.Beal.ElevenWeilIdealFEPair
public import Proofs.Beal.ElevenWeilConeMellin
public import Proofs.Beal.ElevenWeilConeGammaSeries

/-! # The real-ray identity between the ideal theta transform and the partial class zeta -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilPartialZetaMellin

open MeasureTheory NumberField NumberField.Units ElevenWeilThetaUnits ElevenWeilUnitUnfolding
open ElevenWeilLogMellin ElevenWeilIntegralTheta ElevenWeilIdealFEPair
open ElevenWeilRadialMeasure ElevenWeilConeMellin ElevenWeilConeGammaSeries
open scoped Classical nonZeroDivisors ENNReal

variable (K : Type*) [Field K] [NumberField K]

/-- At every real s > 1 the continued theta transform of J, at the field degree times s,
equals the inverse-class partial zeta with its archimedean, ideal and torsion factors. -/
theorem theta_eq_classMellinValue_real (J : (Ideal (𝓞 K))⁰) {s : ℝ} (hs : 1 < s) :
    (radialJacobian K : ℂ) *
      (unitDomainPair (FractionalIdeal.mk0 K J)).Λ (((Module.finrank ℚ K : ℝ) * s : ℝ) : ℂ) =
      classMellinValue K J (s : ℂ) := by
  let d : ℝ := Module.finrank ℚ K
  let P := unitDomainPair (FractionalIdeal.mk0 K J)
  let f (r : ℝ) := (∫ z in unitDomain K, thetaLog (FractionalIdeal.mk0 K J).val r z) - regulator K
  let m := P.Λ ((d*s : ℝ) : ℂ)
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hm : HasMellin (fun r => (f r : ℂ)) ((d * s : ℝ) : ℂ) m := by
    apply unitDomainPair_hasMellin
    change d < d * s
    simpa only [mul_one] using mul_lt_mul_of_pos_left hs hd
  have hpos (r : ℝ) (hr : 0 < r) : 0 ≤ f r := by
    dsimp only [f]
    rw [← toReal_lintegral_nonzeroTheta_unitDomain K J hr]
    exact ENNReal.toReal_nonneg
  obtain ⟨hmre, hmn, hlog⟩ := hasMellin_log_nonneg hm hpos
  have htrans : ENNReal.ofReal m.re = ∫⁻ u : ℝ, radialWeight K s u *
      ∫⁻ z in unitDomain K, nonzeroTheta K J (Real.exp u) z := by
    rw [hlog]
    apply lintegral_congr
    intro u
    rw [lintegral_nonzeroTheta_unitDomain K J (Real.exp_pos u)]
    simp only [radialWeight, f, d, mul_assoc]
  have he := unfolded_cone_mellin J (zero_lt_one.trans hs)
  rw [← htrans, tsum_ofReal_mellinValue_re K J hs] at he
  have hj : 0 ≤ radialJacobian K := by unfold radialJacobian; positivity
  have hv := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hj, ENNReal.toReal_ofReal hmn,
    ENNReal.toReal_ofReal (classMellinValue_re_nonneg K J hs)] at hv
  change (radialJacobian K : ℂ) * m = _
  calc
    _ = ((radialJacobian K * m.re : ℝ) : ℂ) := by rw [Complex.ofReal_mul, ← hmre]
    _ = ((classMellinValue K J (s : ℂ)).re : ℂ) := congrArg Complex.ofReal hv
    _ = _ := (classMellinValue_eq_ofReal K J hs).symm

end Proofs.Beal.ElevenWeilPartialZetaMellin
