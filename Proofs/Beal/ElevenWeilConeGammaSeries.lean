module

public import Proofs.Beal.ElevenWeilConeNormSeries
public import Proofs.Beal.ElevenWeilOrthantMellin
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The Gamma-weighted series of Mellin integrals over ideal cone points -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilConeGammaSeries

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding.fundamentalCone Complex
open ElevenWeilUnitOrbits ElevenWeilClassSeries ElevenWeilConeNormSeries ElevenWeilOrthantMellin
open scoped Classical NumberField nonZeroDivisors ENNReal

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K

/-- The partial class zeta value with its exact norm, torsion and archimedean factors. -/
def classMellinValue (J : (Ideal O)⁰) (s : ℂ) : ℂ :=
  (Ideal.absNorm J.1 : ℂ)^(-s) * (torsionOrder K : ℂ) *
  LSeries (fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)) s *
  Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K /
    (2^nrRealPlaces K * 4^nrComplexPlaces K)

theorem summable_mellinValue (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable fun c : idealSet K J => mellinValue ((coneElement K J c : O) : K) s :=
  (((normTerm_summable K J hs).mul_right _).mul_right _).div_const _

/-- Sum the individual orthant Mellin integrals, for complex arguments in their
half-plane of absolute convergence. -/
theorem tsum_mellinValue (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) :
    ∑' c : idealSet K J, mellinValue ((coneElement K J c : O) : K) s = classMellinValue K J s := by
  change (∑' c, normTerm K J s c * _ * _ / _) = _
  unfold classMellinValue
  rw [tsum_div_const, tsum_mul_right, tsum_mul_right, tsum_normTerm K J hs]

/-- For a positive real argument the Deligne factors are positive and the norm power is
nonnegative, including for the zero element. -/
private theorem mellinValue_real (x : K) {t : ℝ} (ht : 0 < t) :
    ∃ v : ℝ, 0 ≤ v ∧ mellinValue x (t : ℂ) = (v : ℂ) := by
  let a : ℝ := |(Algebra.norm ℚ x : ℝ)|
  let gr : ℝ := Real.pi ^ (-t/2) * Real.Gamma (t/2)
  let gc : ℝ := 2 * (2 * Real.pi)^(-t) * Real.Gamma t
  have ha : 0 ≤ a := abs_nonneg _
  have hgr : Gammaℝ (t : ℂ) = (gr : ℂ) := by
    simp only [gr, Gammaℝ_def, ofReal_mul, ofReal_cpow Real.pi_nonneg, ← Gamma_ofReal,
      ofReal_div, ofReal_ofNat, ofReal_neg]
  have hgc : Gammaℂ (t : ℂ) = (gc : ℂ) := by
    simp only [gc, Gammaℂ_def, ofReal_mul, ofReal_cpow (by positivity : 0 ≤ 2*Real.pi),
      ← Gamma_ofReal, ofReal_ofNat, ofReal_neg]
  have hv : mellinValue x (t : ℂ) =
      ((a^(-t) * gr^nrRealPlaces K * gc^nrComplexPlaces K /
        (2^nrRealPlaces K * 4^nrComplexPlaces K) : ℝ) : ℂ) := by
    simp only [mellinValue, hgr, hgc, ofReal_div, ofReal_mul, ofReal_pow,
      ofReal_cpow ha, ofReal_neg, ofReal_ofNat, a]
  refine ⟨_, ?_, hv⟩
  have hgrpos : 0 < gr := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hgcpos : 0 < gc := mul_pos (by positivity) (Real.Gamma_pos_of_pos ht)
  positivity

theorem mellinValue_re_nonneg (x : K) {t : ℝ} (ht : 0 < t) : 0 ≤ (mellinValue x (t : ℂ)).re := by
  obtain ⟨v, hv, h⟩ := mellinValue_real K x ht
  simpa only [h, ofReal_re] using hv

/-- The partial class zeta expression on the positive real axis has no imaginary part. -/
theorem classMellinValue_eq_ofReal (J : (Ideal O)⁰) {t : ℝ} (ht : 1 < t) :
    classMellinValue K J (t : ℂ) = ((classMellinValue K J (t : ℂ)).re : ℂ) := by
  have h := summable_mellinValue K J (s := (t : ℂ)) ht
  rw [← tsum_mellinValue K J ht, Complex.re_tsum h, Complex.ofReal_tsum]
  apply tsum_congr
  intro c
  obtain ⟨v, _, hv⟩ := mellinValue_real K ((coneElement K J c : O) : K) (zero_lt_one.trans ht)
  rw [hv, ofReal_re]

theorem classMellinValue_re_nonneg (J : (Ideal O)⁰) {t : ℝ} (ht : 1 < t) :
    0 ≤ (classMellinValue K J (t : ℂ)).re := by
  rw [← tsum_mellinValue K J ht, Complex.re_tsum (summable_mellinValue K J ht)]
  exact tsum_nonneg fun _ => mellinValue_re_nonneg K _ (zero_lt_one.trans ht)

/-- The precise positive extended-real sum occurring after the radial Tonelli exchange. -/
theorem tsum_ofReal_mellinValue_re (J : (Ideal O)⁰) {t : ℝ} (ht : 1 < t) :
    ∑' c : idealSet K J, ENNReal.ofReal (mellinValue ((coneElement K J c : O) : K) (t : ℂ)).re =
      ENNReal.ofReal (classMellinValue K J (t : ℂ)).re := by
  have h := summable_mellinValue K J (s := (t : ℂ)) ht
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mellinValue_re_nonneg K _ (zero_lt_one.trans ht))
    (Complex.hasSum_re h.hasSum).summable, ← Complex.re_tsum h, tsum_mellinValue K J ht]

end Proofs.Beal.ElevenWeilConeGammaSeries
