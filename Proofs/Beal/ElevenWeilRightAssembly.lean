module

public import Proofs.Beal.ElevenWeilPrimeReindex
public import Proofs.Beal.ElevenWeilGammaEvaluation
public import Proofs.Beal.ElevenWeilContourLimit
public import Proofs.Beal.ElevenSelmerSignature

/-! # Evaluation of the right vertical line for the field of degree twenty-five -/

@[expose] public noncomputable section
namespace Proofs.Beal.ElevenWeilRightAssembly

open MeasureTheory NumberField Complex Set
open ElevenWeilContourLimit ElevenWeilRectPositive ElevenWeilCompletedLog ElevenWeilCharacterZeros
open ElevenWeilPrimeReindex ElevenWeilPrimeIntegral ElevenWeilEulerLog ElevenWeilLogDerivative
open ElevenWeilMangoldt ElevenWeilClassSeries ElevenWeilTestFourier ElevenWeilAutocorrelation
open ElevenWeilDigammaIntegral ElevenWeilGammaEvaluation ElevenWeilGammaKernels ElevenWeilArchimedean
open ElevenWeilPrimeWeight ElevenWeilInterface ElevenClassCharacterTest
open scoped NumberField Topology

/-- The arithmetic logarithmic derivative is bounded on the line of real part two by
the sum of the absolute Dirichlet terms there. Hence it preserves integrability of the test. -/
theorem arithmetic_integrable {K : Type*} [Field K] [NumberField K] (χ : ClassGroup (𝓞 K) →* ℤˣ)
    {φ : ℝ → ℂ} (hφ : Integrable φ) :
    Integrable (fun u : ℝ => -logDeriv (classLSeries K χ) (line 2 u) * φ u) := by
  let c := mangoldtCoeff χ
  let a (n : ℕ) := ‖LSeries.term c (2 : ℂ) n‖
  have hs (u : ℝ) : 1 < (line 2 u).re := by rw [line_re]; norm_num
  have ha : Summable a := (mangoldt_summable χ (s := (2 : ℂ)) (by norm_num)).norm
  have sumTerm (u : ℝ) : HasSum (fun n => LSeries.term c (line 2 u) n) (LSeries c (line 2 u)) :=
    (mangoldt_summable χ (hs u)).hasSum
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun u : ℝ => LSeries.term c (line 2 u) n) := by
    have hcont : Continuous (fun u : ℝ => LSeries.term c (line 2 u) n) := by
      by_cases hn : n = 0
      · subst n
        simpa only [LSeries.term_zero] using (continuous_const (y := (0:ℂ)) : Continuous (fun _ : ℝ => (0:ℂ)))
      · have hl : Continuous (fun u : ℝ => -(line 2 u)) := by unfold line; fun_prop
        simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        exact continuous_const.mul (hl.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
    exact hcont.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun u : ℝ => LSeries c (line 2 u)) := by
    apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
      (fun N => (Finset.range N).aestronglyMeasurable_fun_sum (fun n _ => hmeas n))
    exact Filter.Eventually.of_forall fun u => (sumTerm u).tendsto_sum_nat
  have hi : Integrable (fun u : ℝ => LSeries c (line 2 u) * φ u) := by
    apply (hφ.norm.const_mul (∑' n, a n)).mono' (hm.mul hφ.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro u
    change ‖LSeries c (line 2 u) * φ u‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (sumTerm u).norm_le_of_bounded ha.hasSum fun n => le_of_eq (by
      simp only [a, LSeries.norm_term_eq, line_re, show (2 : ℂ).re = (2 : ℝ) by norm_num])
  apply hi.congr (Filter.Eventually.of_forall _)
  intro u
  change LSeries c (line 2 u) * φ u = -logDeriv (classLSeries K χ) (line 2 u) * φ u
  rw [logDeriv_classLSeries χ (hs u), neg_neg]

local notation "L" => ElevenSelmerField
local notation "O" => 𝓞 L
local notation "φ" => rightTest b15Width

private theorem width_pos : 0 < b15Width := by norm_num [b15Width]

private def gammaDifference (m u : ℝ) : ℂ :=
  (digamma (line 2 u/m) - digamma 1)*φ u

private def primePart (χ : ClassGroup O →* ℤˣ) (u : ℝ) : ℂ :=
  -logDeriv (classLSeries L χ) (line 2 u)*φ u

private def constantTerm : ℂ :=
  2*Complex.log (Real.sqrt |(discr L : ℝ)|) +
  5*(digamma 1-Complex.log Real.pi) + 20*(digamma 1-Complex.log (2*Real.pi))

private def parts (χ : ClassGroup O →* ℤˣ) (u : ℝ) : ℂ :=
  constantTerm*φ u + 5*gammaDifference 2 u + 20*gammaDifference 1 u - 2*primePart χ u

private theorem twice_point (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) (u : ℝ) :
    2*weightedLog L χ hχ (line 2 u) = parts χ u := by
  have hs : 1 < (line 2 u).re := by rw [line_re]; norm_num
  rw [weightedLog, completed_logDeriv_right L χ hχ hs, elevenSelmer_nrRealPlaces, elevenSelmer_nrComplexPlaces]
  unfold parts constantTerm gammaDifference primePart
  rw [logDeriv_classLSeries χ hs]
  change 2*(φ u * _) = _
  push_cast
  simp only [div_one, neg_neg]
  ring

private theorem parts_integrable (χ : ClassGroup O →* ℤˣ) : Integrable (parts χ) := by
  have hφ := test_integrable width_pos
  have h₂ := digamma_difference_integrable width_pos (Or.inr rfl : (2:ℝ)=1 ∨ (2:ℝ)=2)
  have h₁ := digamma_difference_integrable width_pos (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)=2)
  have hG := ((hφ.const_mul constantTerm).add (h₂.const_mul 5)).add (h₁.const_mul 20)
  exact hG.sub ((arithmetic_integrable χ hφ).const_mul 2)

theorem right_integrable (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) :
    Integrable (fun u : ℝ => weightedLog L χ hχ (line 2 u)) := by
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)) _).mp
  exact (parts_integrable χ).congr (Filter.Eventually.of_forall fun u => (twice_point χ hχ u).symm)

private theorem integral_parts (χ : ClassGroup O →* ℤˣ) :
    (∫ u : ℝ, parts χ u) = constantTerm + 5*((∫ x : ℝ in Ioi 0, placeKernel 2 (scaledKernel b15Width x) x) : ℝ) +
      20*((∫ x : ℝ in Ioi 0, placeKernel 1 (scaledKernel b15Width x) x) : ℝ) -
      (signedSum L 58952625459 (primeWeight b15Width) (fun v => χ (primeClass v)) : ℂ) := by
  have hφ := test_integrable width_pos
  have h₂ : Integrable (gammaDifference 2) := digamma_difference_integrable width_pos (Or.inr rfl)
  have h₁ : Integrable (gammaDifference 1) := digamma_difference_integrable width_pos (Or.inl rfl)
  have hp : Integrable (primePart χ) := arithmetic_integrable χ hφ
  have hC : Integrable (fun u => constantTerm * φ u + 5*gammaDifference 2 u) :=
    (hφ.const_mul constantTerm).add (h₂.const_mul 5)
  have hG : Integrable (fun u => constantTerm * φ u + 5*gammaDifference 2 u + 20*gammaDifference 1 u) :=
    hC.add (h₁.const_mul 20)
  unfold parts
  rw [integral_sub hG (hp.const_mul 2), integral_add hC (h₁.const_mul 20),
    integral_add (hφ.const_mul constantTerm) (h₂.const_mul 5)]
  simp only [integral_const_mul, test_mass width_pos, mul_one]
  change _ + 5*(∫ u, gammaDifference 2 u) + 20*(∫ u, gammaDifference 1 u) - 2*(∫ u, primePart χ u) = _
  rw [show (∫ u, gammaDifference 2 u) = _ from digamma_difference_value width_pos (Or.inr rfl),
    show (∫ u, gammaDifference 1 u) = _ from digamma_difference_value width_pos (Or.inl rfl),
    show 2*(∫ u, primePart χ u) = _ from b15_twice_vertical χ (by norm_num : 1 < (2:ℝ))]

/-- Twice the completed right-line integral is the discriminant logarithm less the
certified archimedean term and the finite signed prime sum. -/
theorem twice_right_value (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) :
    2*(∫ u : ℝ, weightedLog L χ hχ (line 2 u)) =
      ((Real.log |(discr L : ℝ)| - archTerm b15Width -
        signedSum L 58952625459 (primeWeight b15Width) (fun v => χ (primeClass v)) : ℝ) : ℂ) := by
  rw [← integral_const_mul, show (fun u => 2 * weightedLog L χ hχ (line 2 u)) = parts χ from
    funext (twice_point χ hχ), integral_parts]
  have hd : 2 * Complex.log (Real.sqrt |(discr L : ℝ)|) = (Real.log |(discr L : ℝ)| : ℂ) := by
    rw [← Complex.ofReal_log (Real.sqrt_nonneg _), Real.log_sqrt (abs_nonneg _)]
    push_cast
    ring
  have hπ : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have h₂π : Complex.log (2*Real.pi) = (Real.log (2*Real.pi) : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (Complex.ofReal_log (by positivity : 0 ≤ 2*Real.pi)).symm
  have harch := congrArg Complex.ofReal (signed_archimedean width_pos)
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat] at harch ⊢
  unfold constantTerm
  rw [hd, digamma_one, hπ, h₂π]
  linear_combination harch

end Proofs.Beal.ElevenWeilRightAssembly
