module

public import Proofs.Beal.ElevenWeilRadialMeasure
public import Proofs.Beal.ElevenWeilUnitUnfolding

/-! # The full real Mellin integral of the nonzero ideal theta series -/

@[expose] public noncomputable section
namespace Proofs.Beal.ElevenWeilConeMellin

open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open ElevenWeilPlaceScaling ElevenWeilOrthantMellin ElevenWeilRadialMeasure
open ElevenWeilUnitOrbits ElevenWeilUnitUnfolding
open scoped Classical ENNReal NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- The real Mellin weight when u is the logarithm of the common radial scale. -/
def radialWeight (K : Type*) [Field K] [NumberField K] (s u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (u * Module.finrank ℚ K * s))

private def realTerm (x : K) (s : ℝ) (p : ℝ × logSpace K) : ℝ :=
  Real.exp (p.1 * Module.finrank ℚ K * s) * placeGaussian (radialScales p) x

private theorem complexTerm_eq (x : K) (s : ℝ) (p : ℝ × logSpace K) :
    (Real.exp (p.1 * Module.finrank ℚ K) : ℂ)^(s : ℂ) * placeGaussian (radialScales p) x =
      (realTerm x s p : ℂ) := by
  rw [← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul, ← Complex.ofReal_mul]
  rfl

private theorem realTerm_nonneg (x : K) (s : ℝ) (p : ℝ × logSpace K) : 0 ≤ realTerm x s p :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private theorem measurable_weighted (x : K) (s : ℝ) :
    Measurable (fun p : ℝ × logSpace K => radialWeight K s p.1 *
      gaussian K (Real.exp p.1) p.2 x) := by
  have hw : Measurable (fun p : ℝ × logSpace K => radialWeight K s p.1) := by
    unfold radialWeight
    fun_prop
  exact hw.mul (((gaussian_continuous K x).comp ((Real.continuous_exp.comp continuous_fst).prodMk
    continuous_snd)).measurable : Measurable (fun p : ℝ × logSpace K => gaussian K (Real.exp p.1) p.2 x))

/-- One unfolded cone term has the finite Gamma integral of its field element. -/
theorem element_lintegral {x : K} (hx : x ≠ 0) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (radialJacobian K) * (∫⁻ u : ℝ, radialWeight K s u *
      ∫⁻ z : logSpace K, gaussian K (Real.exp u) z x) =
      ENNReal.ofReal (mellinValue x (s : ℂ)).re := by
  have hsc : 0 < (s : ℂ).re := hs
  have hint := integrable_radial_mellin hx hsc
  have heval := integral_radial_mellin hx hsc
  simp_rw [complexTerm_eq] at hint heval
  have hreal : Integrable (realTerm x s) := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hint.re
  rw [integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul] at heval
  have hv := congrArg Complex.re heval
  rw [Complex.ofReal_re] at hv
  rw [← hv, ENNReal.ofReal_mul (by
      unfold radialJacobian
      positivity), ofReal_integral_eq_lintegral_ofReal hreal
        (Filter.Eventually.of_forall (realTerm_nonneg x s))]
  congr 1
  rw [Measure.volume_eq_prod, lintegral_prod _ hreal.aemeasurable.ennreal_ofReal]
  apply lintegral_congr
  intro u
  rw [← lintegral_const_mul' (radialWeight K s u)
    (fun z : logSpace K => gaussian K (Real.exp u) z x) ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- Tonelli unfolds the full real Mellin integral into the field-element Gamma terms. The
identity takes values in the extended nonnegative reals throughout the half-line s > 0. -/
theorem unfolded_cone_mellin (J : (Ideal (𝓞 K))⁰) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (radialJacobian K) * (∫⁻ u : ℝ, radialWeight K s u *
      ∫⁻ z in unitDomain K, nonzeroTheta K J (Real.exp u) z) =
      ∑' c : idealSet K J, ENNReal.ofReal (mellinValue ((coneElement K J c : 𝓞 K) : K) (s : ℂ)).re := by
  let : Countable (𝓞 K) := (Module.Free.chooseBasis ℤ (𝓞 K)).repr.toEquiv.countable_iff.mpr inferInstance
  have hinj : Function.Injective (fun c => (coneElement K J c : 𝓞 K)) := by
    intro c d h
    apply Subtype.ext
    rw [← embed_coneElement K J c, ← embed_coneElement K J d]
    exact congrArg (fun m : 𝓞 K => mixedEmbedding K (m : K)) h
  let : Countable (idealSet K J) := hinj.countable
  simp_rw [lintegral_unitDomain K J, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum, ← ENNReal.tsum_mul_left]
  · apply tsum_congr
    intro c
    apply element_lintegral _ hs
    exact_mod_cast (coneElement K J c).property.2
  · intro c
    let x : K := (coneElement K J c : 𝓞 K)
    have hm : Measurable (fun u : ℝ => ∫⁻ z : logSpace K,
        radialWeight K s u * gaussian K (Real.exp u) z x) :=
      (measurable_weighted x s).lintegral_prod_right'
    change AEMeasurable (fun u : ℝ => radialWeight K s u * ∫⁻ z, gaussian K (Real.exp u) z x) volume
    have he (u : ℝ) : radialWeight K s u * (∫⁻ z, gaussian K (Real.exp u) z x) =
        ∫⁻ z, radialWeight K s u * gaussian K (Real.exp u) z x :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    simp_rw [he]
    exact hm.aemeasurable

end Proofs.Beal.ElevenWeilConeMellin
