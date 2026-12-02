module

public import Proofs.Beal.ElevenWeilCharacterZeros
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! # The logarithmic derivative of the completed ordinary sign L-series -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilCompletedLog

open NumberField NumberField.Units NumberField.InfinitePlace Complex Real Filter Set
open ElevenWeilCharacterZeros ElevenWeilCharacterMellin ElevenWeilEulerLog
open ElevenWeilLogDerivative ElevenWeilMangoldt ElevenWeilClassSeries ElevenWeilDualCharacter
open scoped NumberField Topology

private theorem product_rate {f g : ℂ → ℂ} {a b s : ℂ}
    (hf : HasDerivAt f (a*f s) s) (hg : HasDerivAt g (b*g s) s) :
    HasDerivAt (fun z => f z*g z) ((a+b)*(f s*g s)) s := by
  convert hf.mul hg using 1
  ring

private theorem power_rate {f : ℂ → ℂ} {a s : ℂ} (hf : HasDerivAt f (a*f s) s) (n : ℕ) :
    HasDerivAt (fun z => f z^n) ((n*a)*f s^n) s := by
  induction n with
  | zero => simpa using hasDerivAt_const s (1:ℂ)
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using product_rate ih hf

private theorem exp_rate {q s : ℂ} (hq : q ≠ 0) :
    HasDerivAt (fun z : ℂ => q^z) (Complex.log q*q^s) s := by
  simpa only [mul_comm] using (Complex.hasStrictDerivAt_const_cpow (y := s) (Or.inl hq)).hasDerivAt

private theorem gamma_rate {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Complex.Gamma (digamma s * Complex.Gamma s) s := by
  rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Gamma_ne_zero_of_re_pos hs)]
  exact (hasDerivAt_Gamma_of_re_pos hs).differentiableAt.hasDerivAt

/-- Both the argument s/2 and the power of π contribute half factors at a real place. -/
theorem gammaReal_rate {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Gammaℝ (((digamma (s/2) - Complex.log π)/2) * Gammaℝ s) s := by
  have h₂ : 0 < (s/2).re := by simpa using half_pos hs
  have hg := (gamma_rate h₂).comp s ((hasDerivAt_id s).div_const 2)
  have hp := (exp_rate (s := -s/2) (q := (π : ℂ))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).comp s ((hasDerivAt_id s).neg.div_const 2)
  convert hp.mul hg using 1
  · funext z
    rfl
  · dsimp [Gammaℝ]
    ring

/-- At a complex place the factor two is constant and the exponential base is 2π. -/
theorem gammaComplex_rate {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Gammaℂ ((digamma s - Complex.log (2*π)) * Gammaℂ s) s := by
  have hp := (exp_rate (s := -s) (q := (2*π : ℂ)) (by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).comp s
      (hasDerivAt_id s).neg
  convert (hp.const_mul (2:ℂ)).mul (gamma_rate hs) using 1
  · funext z
    rfl
  · dsimp [Gammaℂ]
    ring

variable (K : Type*) [Field K] [NumberField K]
variable (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1)

/-- All four parts of the true completed logarithmic derivative on its right half-plane. -/
theorem completed_logDeriv_right {s : ℂ} (hs : 1 < s.re) :
    logDeriv (completed K χ hχ) s =
      Complex.log (Real.sqrt |(discr K : ℝ)|) +
      (nrRealPlaces K : ℂ) * ((digamma (s/2)-Complex.log π)/2) +
      (nrComplexPlaces K : ℂ) * (digamma s-Complex.log (2*π)) -
      LSeries (mangoldtCoeff χ) s := by
  let q : ℂ := Real.sqrt |(discr K : ℝ)|
  let C : ℂ := (torsionOrder K : ℂ)/(2^nrRealPlaces K * 4^nrComplexPlaces K)
  let U := fun z : ℂ => q^z * Gammaℝ z^nrRealPlaces K * Gammaℂ z^nrComplexPlaces K * classLSeries K χ z
  have hpos : 0 < s.re := zero_lt_one.trans hs
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr
    (by exact_mod_cast discr_ne_zero K : (discr K : ℝ) ≠ 0))).ne'
  have hl : HasDerivAt (classLSeries K χ)
      ((-LSeries (mangoldtCoeff χ) s) * classLSeries K χ s) s := by
    rw [← logDeriv_classLSeries χ hs, logDeriv_apply, div_mul_cancel₀ _ (classLSeries_ne_zero χ hs)]
    exact (hasDerivAt_classLSeries χ hs).differentiableAt.hasDerivAt
  have hu := product_rate (product_rate (product_rate (exp_rate (s := s) hq)
    (power_rate (gammaReal_rate hpos) (nrRealPlaces K)))
    (power_rate (gammaComplex_rate hpos) (nrComplexPlaces K))) hl
  have he : completed K χ hχ =ᶠ[𝓝 s] (fun z => U z * C) := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) continuous_re).mem_nhds hs] with z hz
    rw [ordinary_value K χ hχ hz]
    unfold characterMellinFactor
    dsimp [U,C,q]
    ring
  rw [logDeriv_apply, he.deriv_eq, (hu.mul_const C).deriv, he.self_of_nhds]
  have hne : U s * C ≠ 0 := by
    change (fun z => U z * C) s ≠ 0
    rw [← he.self_of_nhds]
    exact nonzero_right K χ hχ hs
  apply (div_eq_iff hne).mpr
  dsimp [U,q]
  ring

/-- Reflecting the completed function changes the sign of its logarithmic derivative. -/
theorem completed_logDeriv_reflection (s : ℂ) :
    logDeriv (completed K χ hχ) (1-s) = -logDeriv (completed K χ hχ) s := by
  let F := completed K χ hχ
  let e := complexSign K χ (differentClass K)
  have he : e ≠ 0 := by
    change ((χ (differentClass K) : ℤ) : ℂ) ≠ 0
    exact_mod_cast (χ (differentClass K)).ne_zero
  have hfun : F ∘ (fun z : ℂ => 1-z) = (fun z => e*F z) := funext (reflection K χ hχ)
  have h := congrArg (fun g : ℂ → ℂ => logDeriv g s) hfun
  have hd : HasDerivAt (fun z : ℂ => 1-z) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
  rw [logDeriv_comp ((entire K χ hχ) (1-s)) hd.differentiableAt, hd.deriv,
    logDeriv_const_mul s e he, mul_neg_one] at h
  exact neg_eq_iff_eq_neg.mp h

end Proofs.Beal.ElevenWeilCompletedLog
