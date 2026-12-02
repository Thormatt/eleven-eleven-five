module

public import Proofs.Beal.ElevenWeilPartialZetaMellin
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.NumberTheory.LSeries.Deriv

/-! # Analytic continuation of the partial ideal class zeta function -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilPartialZetaContinuation

open Complex NumberField NumberField.InfinitePlace NumberField.Units Set Filter
open ElevenWeilRadialMeasure ElevenWeilIdealFEPair ElevenWeilClassSeries
open ElevenWeilPartialZetaMellin ElevenWeilConeGammaSeries
open scoped Topology nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

/-- The unit-domain theta transform in the usual zeta variable. -/
def completedPartialZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  (radialJacobian K : ℂ) * (unitDomainPair (FractionalIdeal.mk0 K J)).Λ
    ((Module.finrank ℚ K : ℂ) * s)

/-- The entire multiplier removing the arithmetic and archimedean factors. -/
def inverseMellinFactor (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  (Ideal.absNorm J.1 : ℂ) ^ s / (torsionOrder K : ℂ) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
    (2 ^ nrRealPlaces K * 4 ^ nrComplexPlaces K)

/-- The continuation of the ordinary Dirichlet series of the inverse ideal class of J. -/
def partialZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  completedPartialZeta K J s * inverseMellinFactor K J s

private theorem differentiableAt_completed (J : (Ideal (𝓞 K))⁰) {s : ℂ}
    (h₀ : s ≠ 0) (h₁ : s ≠ 1) : DifferentiableAt ℂ (completedPartialZeta K J) s := by
  let d : ℂ := Module.finrank ℚ K
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hds : d*s ≠ d := fun h => h₁ (mul_left_cancel₀ hd (h.trans (mul_one d).symm))
  have hΛ : DifferentiableAt ℂ (unitDomainPair (FractionalIdeal.mk0 K J)).Λ (d*s) :=
    differentiableAt_average _ _ _ _ (mul_ne_zero hd h₀) hds
  exact (hΛ.comp s (differentiableAt_id.const_mul d)).const_mul _

private theorem polesComplement_open : IsOpen {s : ℂ | s ≠ 0 ∧ s ≠ 1} :=
  (isOpen_compl_singleton (x := (0 : ℂ))).inter (isOpen_compl_singleton (x := (1 : ℂ)))

theorem completedPartialZeta_analytic (J : (Ideal (𝓞 K))⁰) :
    AnalyticOnNhd ℂ (completedPartialZeta K J) {s : ℂ | s ≠ 0 ∧ s ≠ 1} :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (differentiableAt_completed K J hs.1 hs.2).differentiableWithinAt) polesComplement_open

private theorem norm_ne_zero (J : (Ideal (𝓞 K))⁰) : (Ideal.absNorm J.1 : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'

theorem partialZeta_analytic (J : (Ideal (𝓞 K))⁰) :
    AnalyticOnNhd ℂ (partialZeta K J) {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
  apply DifferentiableOn.analyticOnNhd _ polesComplement_open
  intro s hs
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (Ideal.absNorm J.1 : ℂ)^z) s :=
    differentiableAt_id.const_cpow (Or.inl (norm_ne_zero K J))
  have hfac : DifferentiableAt ℂ (inverseMellinFactor K J) s :=
    (((hpow.div_const _).mul ((differentiable_Gammaℝ_inv s).pow _)).mul
      ((differentiable_Gammaℂ_inv s).pow _)).mul_const _
  exact ((differentiableAt_completed K J hs.1 hs.2).mul hfac).differentiableWithinAt

private theorem complexGamma_ne_zero {s : ℂ} (h : 0 < s.re) : Gammaℂ s ≠ 0 := by
  simp [Gammaℂ_def, Gamma_ne_zero_of_re_pos h, Real.pi_ne_zero]

private theorem mellin_normalized (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 0 < s.re) :
    classMellinValue K J s * inverseMellinFactor K J s =
      LSeries (fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)) s := by
  have hN := (cpow_ne_zero_iff.mpr (Or.inl (norm_ne_zero K J)) :
    (Ideal.absNorm J.1 : ℂ)^s ≠ 0)
  have ht : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  unfold classMellinValue inverseMellinFactor
  simp only [cpow_neg, inv_pow]
  field_simp [hN, ht, Gammaℝ_ne_zero_of_re_pos hs, complexGamma_ne_zero hs]

/-- The continued ordinary zeta agrees with the inverse-class Dirichlet series
throughout its half-plane of absolute convergence. -/
theorem partialZeta_eq_LSeries (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    partialZeta K J s = LSeries (fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)) s := by
  let a : ℕ → ℂ := fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)
  let U : Set ℂ := {z | 1 < z.re}
  have hab : LSeries.abscissaOfAbsConv a ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h =>
      classCoeff_summable K _ h
  have hseries : AnalyticOnNhd ℂ (LSeries a) U := by
    apply (LSeries_analyticOnNhd a).mono
    exact fun z hz => hab.trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  have hzeta : AnalyticOnNhd ℂ (partialZeta K J) U := by
    apply (partialZeta_analytic K J).mono
    intro z hz
    change 1 < z.re at hz
    constructor <;> rintro rfl <;> norm_num at hz
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (2 : ℝ)) (𝓝[≠] ((2 : ℝ) : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by
        filter_upwards [self_mem_nhdsWithin (s := ({2}ᶜ : Set ℝ))] with t ht
        change (t : ℂ) ≠ ((2 : ℝ) : ℂ)
        exact_mod_cast (show t ≠ 2 from ht)⟩
  apply hzeta.eqOn_of_preconnected_of_frequently_eq hseries (convex_halfSpace_re_gt 1).isPreconnected
    (z₀ := ((2 : ℝ) : ℂ)) (by norm_num [U]) _ hs
  apply ht.frequently
  apply Filter.Eventually.frequently
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with t ht'
  unfold partialZeta completedPartialZeta
  have he := theta_eq_classMellinValue_real K J ht'
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at he
  rw [he]
  exact mellin_normalized K J (s := (t : ℂ)) (lt_trans zero_lt_one ht')

/-- The original Gamma-weighted theta identity for complex s. -/
theorem theta_eq_classMellinValue (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (radialJacobian K : ℂ) * (unitDomainPair (FractionalIdeal.mk0 K J)).Λ
      ((Module.finrank ℚ K : ℂ) * s) = classMellinValue K J s := by
  have hp := lt_trans zero_lt_one hs
  have hfac : inverseMellinFactor K J s ≠ 0 := by
    unfold inverseMellinFactor
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero
      (cpow_ne_zero_iff.mpr (Or.inl (norm_ne_zero K J)))
      (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)))
      (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hp))))
      (pow_ne_zero _ (inv_ne_zero (complexGamma_ne_zero hp))))
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by norm_num : (4 : ℂ) ≠ 0)))
  exact mul_right_cancel₀ hfac ((partialZeta_eq_LSeries K J hs).trans (mellin_normalized K J hp).symm)

end Proofs.Beal.ElevenWeilPartialZetaContinuation
