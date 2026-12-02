module

public import Proofs.Beal.ElevenWeilIdealDilation
public import Proofs.Beal.ElevenWeilPartialZetaContinuation

/-! # The Mellin value for arbitrary nonzero fractional ideals -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilFractionalMellin

open MeasureTheory NumberField NumberField.Units NumberField.InfinitePlace Complex
open ElevenWeilUnitUnfolding ElevenWeilThetaUnits ElevenWeilClassSeries ElevenWeilIdealFEPair
open ElevenWeilRadialMeasure ElevenWeilIdealDilation ElevenWeilPartialZetaContinuation
open ElevenWeilConeGammaSeries
open scoped Classical nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K
local notation "FI" => FractionalIdeal O⁰ K

/-- Archimedean and torsion factors for the ordinary partial zeta function of a class. -/
def classGammaSeries (C : ClassGroup O) (s : ℂ) : ℂ :=
  (torsionOrder K : ℂ) * LSeries (fun n => (classCount K C n : ℂ)) s *
    Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K /
      (2 ^ nrRealPlaces K * 4 ^ nrComplexPlaces K)

private def radialFunction (I : FIˣ) (r : ℝ) : ℂ :=
  ((∫ z in unitDomain K, thetaLog I.val r z) - regulator K : ℝ)

/-- A positive integer dilation multiplies the convergent Mellin value by n to minus the
Mellin exponent. -/
theorem transform_dilate (I : FIˣ) (J : (Ideal O)⁰) {n : ℕ} (hn : 0 < n)
    (he : (J.val : FI) = dilate I.val n) {σ : ℂ} (hσ : (Module.finrank ℚ K : ℝ) < σ.re) :
    (unitDomainPair (FractionalIdeal.mk0 K J)).Λ σ =
      (n : ℂ)^(-σ) * (unitDomainPair I).Λ σ := by
  have hJ : HasMellin (radialFunction K (FractionalIdeal.mk0 K J)) σ
      ((unitDomainPair (FractionalIdeal.mk0 K J)).Λ σ) := unitDomainPair_hasMellin _ hσ
  have hI : HasMellin (radialFunction K I) σ ((unitDomainPair I).Λ σ) :=
    unitDomainPair_hasMellin _ hσ
  have hfun : radialFunction K (FractionalIdeal.mk0 K J) =
      (fun r => radialFunction K I ((n : ℝ) * r)) := by
    funext r
    simp only [radialFunction, FractionalIdeal.coe_mk0, he, thetaLog_dilate _ hn, mul_comm r (n : ℝ)]
  rw [← hJ.2, hfun, mellin_comp_mul_left _ _ (by exact_mod_cast hn), smul_eq_mul,
    Complex.ofReal_natCast, hI.2]

private theorem norm_power_dilate (I : FIˣ) (J : (Ideal O)⁰) {n : ℕ}
    (he : (J.val : FI) = dilate I.val n) (s : ℂ) :
    (Ideal.absNorm J.val : ℂ)^(-s) = (n : ℂ)^(-((Module.finrank ℚ K : ℂ) * s)) *
      (((FractionalIdeal.absNorm I.val : ℝ) : ℂ)^(-s)) := by
  have hq := congrArg FractionalIdeal.absNorm he
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_dilate] at hq
  have hr : (Ideal.absNorm J.val : ℝ) =
      (n : ℝ)^Module.finrank ℚ K * (FractionalIdeal.absNorm I.val : ℝ) := by exact_mod_cast hq
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ (FractionalIdeal.absNorm I.val : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg I.val
  rw [← Complex.ofReal_natCast, hr, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (pow_nonneg hn0 _) hi0]
  congr 1
  rw [← mul_neg, ← Complex.ofReal_natCast n,
    ← Complex.ofReal_natCast (Module.finrank ℚ K),
    Complex.cpow_mul_ofReal_nonneg hn0, Real.rpow_natCast]

/-- Uniform partial zeta identity, including for the fractional different-dual of an ideal. -/
theorem theta_eq_fractional_class_series (I : FIˣ) {s : ℂ} (hs : 1 < s.re) :
    (radialJacobian K : ℂ) * (unitDomainPair I).Λ ((Module.finrank ℚ K : ℂ) * s) =
      (((FractionalIdeal.absNorm I.val : ℝ) : ℂ)^(-s)) *
        classGammaSeries K (ClassGroup.mk K I)⁻¹ s := by
  obtain ⟨n, J, hn, he⟩ := exists_integral_dilate I
  have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hσ : (Module.finrank ℚ K : ℝ) < ((Module.finrank ℚ K : ℂ) * s).re := by
    simpa [Complex.mul_re] using mul_lt_mul_of_pos_left hs hd
  have h := theta_eq_classMellinValue K J hs
  rw [transform_dilate K I J hn he hσ] at h
  have hclass := class_of_dilate I hn J he
  unfold classMellinValue at h
  rw [norm_power_dilate K I J he s, hclass] at h
  apply mul_left_cancel₀ (a := (n : ℂ)^(-((Module.finrank ℚ K : ℂ)*s)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn.ne')))
  unfold classGammaSeries
  linear_combination h

end Proofs.Beal.ElevenWeilFractionalMellin
