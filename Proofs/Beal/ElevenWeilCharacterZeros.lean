module

public import Proofs.Beal.ElevenWeilDualCharacter
public import Proofs.Beal.ElevenWeilEulerBounds
public import Proofs.Beal.ElevenWeilGammaBounds

/-! # Zeros of the completed ordinary ideal class sign series -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilCharacterZeros

open NumberField NumberField.Units NumberField.InfinitePlace Complex Real
open ElevenWeilCharacterPair ElevenWeilCharacterMellin ElevenWeilRadialMeasure
open ElevenWeilDualCharacter ElevenWeilEulerLog ElevenWeilEulerBounds ElevenWeilClassSeries
open ElevenWeilGammaBounds
open scoped NumberField

/-- The entire transform in the ordinary Dirichlet variable, including the radial Jacobian. -/
def completed (K : Type*) [Field K] [NumberField K] (χ : ClassGroup (𝓞 K) →* ℤˣ)
    (hχ : χ ≠ 1) (s : ℂ) : ℂ :=
  (ElevenWeilRadialMeasure.radialJacobian K : ℂ) *
    (ElevenWeilCharacterPair.characterPair K χ hχ).Λ ((Module.finrank ℚ K : ℂ)*s)

variable (K : Type*) [Field K] [NumberField K]
variable (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1)

theorem entire : Differentiable ℂ (completed K χ hχ) :=
  ((characterPair_entire K χ hχ).comp (differentiable_id.const_mul
    (Module.finrank ℚ K : ℂ))).const_mul (radialJacobian K : ℂ)

theorem ordinary_value {s : ℂ} (hs : 1 < s.re) :
    completed K χ hχ s = characterMellinFactor K s * classLSeries K χ s :=
  characterPair_eq_classLSeries K χ hχ hs

theorem reflection (s : ℂ) : completed K χ hχ (1-s) =
    complexSign K χ (differentClass K) * completed K χ hχ s := by
  unfold completed
  rw [character_functional_equation]
  ring

private theorem sqrt_discr_pos : 0 < Real.sqrt |(discr K : ℝ)| :=
  Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))

theorem nonzero_right {s : ℂ} (hs : 1 < s.re) : completed K χ hχ s ≠ 0 := by
  rw [ordinary_value K χ hχ hs]
  apply mul_ne_zero _ (classLSeries_ne_zero χ hs)
  have hpos : 0 < s.re := lt_trans zero_lt_one hs
  have hD := Complex.ofReal_ne_zero.mpr (sqrt_discr_pos K).ne'
  have hT : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hC : Gammaℂ s ≠ 0 := by simp [Gammaℂ_def, Gamma_ne_zero_of_re_pos hpos, Real.pi_ne_zero]
  unfold characterMellinFactor
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (cpow_ne_zero_iff.mpr (Or.inl hD)) hT) (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hpos)))
    (pow_ne_zero _ hC)) (by norm_num)

theorem zero_in_strip {s : ℂ} (hz : completed K χ hχ s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 := by
  constructor
  · by_contra! h
    have hr : 1 < (1-s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    apply nonzero_right K χ hχ hr
    rw [reflection, hz, mul_zero]
  · exact le_of_not_gt (fun h => nonzero_right K χ hχ h hz)

/-- A lower bound at every reference height, with the exact finite denominators from the
Mellin normalization. Only the displayed exponentials vary with height. -/
theorem reference_lower (t : ℝ) :
    (|(discr K : ℝ)| * torsionOrder K *
      (π^(-1 : ℝ) * Real.exp (-(π*|t|)/4))^nrRealPlaces K *
      (2*(2*π)^(-2 : ℝ) * Real.exp (-(π*|t|)/2))^nrComplexPlaces K /
      (2^nrRealPlaces K * 4^nrComplexPlaces K)) * Real.exp (-logMajorant χ 2) ≤
        ‖completed K χ hχ ((t : ℂ)*I+2)‖ := by
  let s : ℂ := (t : ℂ)*I+2
  have hs : s.re = 2 := by simp [s]
  have he := (classLSeries_norm_bounds χ (a := 2) (by norm_num : (1:ℝ)<2)
    (s := s) hs.ge).1
  change _ ≤ ‖completed K χ hχ s‖
  rw [ordinary_value K χ hχ (by rw [hs]; norm_num), norm_mul]
  apply mul_le_mul _ he (Real.exp_pos _).le (norm_nonneg _)
  unfold characterMellinFactor
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    norm_cpow_eq_rpow_re_of_pos (sqrt_discr_pos K), hs, Real.rpow_two,
    Real.sq_sqrt (abs_nonneg _), Complex.norm_ofNat]
  gcongr
  · exact gammaReal_lower t
  · exact gammaComplex_lower t

/-- The reference line stays above a positive constant times a fixed exponential. -/
theorem exists_reference_lower :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      C * Real.exp (-A * |t|) ≤ ‖completed K χ hχ ((t : ℂ)*I+2)‖ := by
  let u := nrRealPlaces K
  let v := nrComplexPlaces K
  let A : ℝ := u*(π/4) + v*(π/2)
  let C := |(discr K : ℝ)| * torsionOrder K * (π^(-1 : ℝ))^u *
    (2*(2*π)^(-2 : ℝ))^v / ((2:ℝ)^u * 4^v) * Real.exp (-logMajorant χ 2)
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hT : (0:ℝ) < torsionOrder K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (torsionOrder_ne_zero K))
  refine ⟨C, by dsimp [C]; positivity, A, by dsimp [A]; positivity, fun t => ?_⟩
  have he : Real.exp (-A * |t|) =
      Real.exp (-(π*|t|)/4)^u * Real.exp (-(π*|t|)/2)^v := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    dsimp [A]
    ring
  refine le_trans (le_of_eq ?_) (reference_lower K χ hχ t)
  rw [he, mul_pow, mul_pow]
  dsimp [C, u, v]
  ring

end Proofs.Beal.ElevenWeilCharacterZeros
