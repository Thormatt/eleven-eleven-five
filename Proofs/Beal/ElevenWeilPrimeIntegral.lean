module

public import Proofs.Beal.ElevenWeilTestFourier
public import Proofs.Beal.ElevenWeilEulerLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The arithmetic vertical integral in the ordinary ideal class explicit formula -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilPrimeIntegral

open NumberField MeasureTheory Filter Set Complex Real
open ElevenWeilTestFourier ElevenWeilStrip ElevenWeilEulerLog
open ElevenWeilLogDerivative ElevenWeilMangoldt ElevenWeilClassSeries
open scoped FourierTransform NumberField

variable {K : Type*} [Field K] [NumberField K]
local notation "O" => 𝓞 K

theorem line_re (σ u : ℝ) : (line σ u).re = σ := by simp [line]

/-- Multiplying by any integrable height weight permits termwise integration on the right of
absolute convergence. The dominating coefficients are the absolute Dirichlet terms at σ. -/
theorem hasSum_vertical_terms (χ : ClassGroup O →* ℤˣ) {σ : ℝ} (hσ : 1 < σ)
    {φ : ℝ → ℂ} (hφ : Integrable φ) :
    HasSum (fun n => ∫ u : ℝ, LSeries.term (mangoldtCoeff χ) (line σ u) n * φ u)
      (∫ u : ℝ, -logDeriv (classLSeries K χ) (line σ u) * φ u) := by
  let c := mangoldtCoeff χ
  let a := fun n => ‖LSeries.term c (σ : ℂ) n‖
  have ha : Summable a := (mangoldt_summable χ (s := (σ : ℂ)) hσ).norm
  apply hasSum_integral_of_dominated_convergence (fun n u => a n * ‖φ u‖)
  · intro n
    have hc : Continuous (fun u : ℝ => LSeries.term c (line σ u) n) := by
      by_cases hn : n = 0
      · simpa only [hn, LSeries.term_zero] using (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))
      · have hb : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hl : Continuous (fun u : ℝ => -(line σ u)) := by unfold line; fun_prop
        simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        exact continuous_const.mul (hl.const_cpow (Or.inl hb))
    exact hc.aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · intro n
    filter_upwards with u
    apply le_of_eq
    simp only [norm_mul, a, c, LSeries.norm_term_eq, line_re, Complex.ofReal_re]
  · exact Eventually.of_forall fun u => ha.mul_right ‖φ u‖
  · simpa only [tsum_mul_right] using hφ.norm.const_mul (∑' n, a n)
  · filter_upwards with u
    have hs : 1 < (line σ u).re := by simpa only [line_re] using hσ
    rw [logDeriv_classLSeries χ hs, neg_neg]
    exact (mangoldt_summable χ hs).hasSum.mul_right (φ u)

/-- The Fourier inversion value contributed by an arithmetic norm n. -/
def normContribution (χ : ClassGroup O →* ℤˣ) (h : ℝ → ℝ) (n : ℕ) : ℂ :=
  mangoldtCoeff χ n * ((h (Real.log n) / Real.cosh (Real.log n/2) / Real.sqrt n : ℝ) : ℂ)

theorem vertical_logDeriv (χ : ClassGroup O →* ℤˣ) {h : ℝ → ℝ} (hh : Continuous h)
    (he : ∀ x, h (-x) = h x) {T : ℝ} (hT : 0 ≤ T) (hs : ∀ x ∉ Icc (-T) T, h x = 0)
    {σ : ℝ} (hσ : 1 < σ) (hf : Integrable (𝓕 (tilted h σ))) :
    (∫ u : ℝ, -logDeriv (classLSeries K χ) (line σ u) * compactTransform h T (line σ u)) =
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp T⌋₊, normContribution χ h n := by
  let φ := fun u => compactTransform h T (line σ u)
  have hφ : Integrable φ := by simpa only [φ, compactTransform_line hh he hT hs] using hf
  have hi := (hasSum_vertical_terms χ hσ hφ).tsum_eq.symm
  change (∫ u, -logDeriv (classLSeries K χ) (line σ u) * φ u) = _
  rw [hi]
  have term (n : ℕ) :
      (∫ u : ℝ, LSeries.term (mangoldtCoeff χ) (line σ u) n * φ u) = normContribution χ h n := by
    by_cases hn : n = 0
    · simp [hn, normContribution]
    · simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc,
        integral_const_mul, φ]
      rw [← Complex.ofReal_natCast n, dirichlet_vertical hh he hT hs σ
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hf]
      rfl
  simp_rw [term]
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · simp [hz, normContribution]
  have hn' : ⌊Real.exp T⌋₊ < n := by
    rw [Finset.mem_Icc, not_and] at hn
    exact lt_of_not_ge (hn (Nat.one_le_iff_ne_zero.mpr hz))
  have hlog : T < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
      ((Nat.floor_lt (Real.exp_pos _).le).mp hn')
  simp [normContribution, hs _ (fun hm => hlog.not_ge hm.2)]

end Proofs.Beal.ElevenWeilPrimeIntegral
