module

public import Proofs.Beal.ElevenWeilCharacterPair
public import Proofs.Beal.ElevenWeilPartialZetaContinuation

/-! # The theta Mellin transform of an ordinary ideal class character -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilCharacterMellin

open Complex NumberField NumberField.Units NumberField.InfinitePlace
open ElevenWeilRadialMeasure ElevenWeilRadialInversion ElevenWeilIdealFEPair
open ElevenWeilNormalizedPair ElevenWeilCharacterPair ElevenWeilPartialZetaContinuation
open ElevenWeilConeGammaSeries ElevenWeilClassSeries
open scoped Classical NumberField nonZeroDivisors

private theorem finite_mellin {ι : Type*} (S : Finset ι) (w : ι → ℂ)
    (f : ι → ℝ → ℂ) (v : ι → ℂ) {z : ℂ} (hm : ∀ i, HasMellin (f i) z (v i)) :
    HasMellin (fun r => ∑ i ∈ S, w i * f i r) z (∑ i ∈ S, w i * v i) := by
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | insert i S hi ih =>
    have h : HasMellin (fun r => w i * f i r) z (w i * v i) := by
      simpa only [smul_eq_mul, (hm i).2] using hasMellin_const_smul (hm i).1 (w i)
    simpa only [Finset.sum_insert hi, h.2, ih.2] using
      hasMellin_add h.1 ih.1

private theorem sum_transforms {ι : Type*} [Fintype ι] (G : WeakFEPair ℂ)
    (P : ι → WeakFEPair ℂ) (w : ι → ℂ) (c : ℂ) (hw : ∑ i, w i = 0)
    (hG : G.f₀ = 0) (hc : ∀ i, (P i).f₀ = c) (hf : ∀ r, G.f r = ∑ i, w i * (P i).f r)
    {z : ℂ} (hz : G.k < z.re) (hp : ∀ i, (P i).k < z.re) :
    G.Λ z = ∑ i, w i * (P i).Λ z := by
  have h := finite_mellin Finset.univ w (fun i r => (P i).f r - (P i).f₀)
    (fun i => (P i).Λ z) (fun i => (P i).hasMellin (hp i))
  rw [← (G.hasMellin hz).2, ← h.2]
  congr 1
  funext r
  simp only [hG, sub_zero, hf, hc, sum_centered w hw (fun i => (P i).f) c r]

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K

/-- The primal transform is a finite signed sum of normalized ideal transforms. -/
theorem characterPair_Λ_eq_sum (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) {z : ℂ}
    (hz : (Module.finrank ℚ K : ℝ) < z.re) :
    (characterPair K χ hχ).Λ z = ∑ C, complexSign K χ C * (classPair K C).Λ z :=
  sum_transforms _ _ _ (regulator K) (sign_orthogonality K χ hχ) rfl
    (fun C => (normalizedPair_constants (FractionalIdeal.mk0 K (classIdeal K C))).1)
    (fun _ => rfl) hz (fun _ => hz)

/-- The same Mellin linearity on the dual side, before any class permutation. -/
theorem characterPair_symm_Λ_eq_sum (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) {z : ℂ}
    (hz : (Module.finrank ℚ K : ℝ) < z.re) :
    (characterPair K χ hχ).symm.Λ z = ∑ C, complexSign K χ C * (classPair K C).symm.Λ z :=
  sum_transforms _ _ _ (regulator K) (sign_orthogonality K χ hχ) rfl
    (fun C => (normalizedPair_constants (FractionalIdeal.mk0 K (classIdeal K C))).2)
    (fun _ => rfl) hz (fun _ => hz)

/-- Cancel the ideal norm against the reciprocal radial scaling in the complex exponent.
The surviving discriminant factor is common to every fractional ideal. -/
theorem normalized_arithmetic_factor (I : (FractionalIdeal O⁰ K)ˣ) (s : ℂ) :
    (scale I : ℂ)^(-((Module.finrank ℚ K : ℂ)*s)) * ((FractionalIdeal.absNorm I.val : ℝ) : ℂ)^(-s) =
      (Real.sqrt |(discr K : ℝ)| : ℂ)^s := by
  have hq : 0 < FractionalIdeal.absNorm I.val := lt_of_le_of_ne
    (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero))
  have hn : 0 < (FractionalIdeal.absNorm I.val : ℝ) := by exact_mod_cast hq
  have hn' : ((FractionalIdeal.absNorm I.val : ℝ) : ℂ)^s ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hn.ne'))
  rw [← mul_neg, ← ofReal_natCast (Module.finrank ℚ K),
    cpow_mul_ofReal_nonneg (scale_pos I).le, scale_rpow_degree, ofReal_inv,
    inv_cpow_ofReal_nonneg (idealFactor_pos I).le, cpow_neg, inv_inv,
    idealFactor, ofReal_mul, mul_cpow_ofReal_nonneg hn.le (Real.sqrt_nonneg _), cpow_neg]
  field_simp [hn']

/-- The archimedean factor for the radial theta transform at the field degree times s. -/
def characterMellinFactor (s : ℂ) : ℂ :=
  (Real.sqrt |(discr K : ℝ)| : ℂ)^s * (torsionOrder K : ℂ) *
    Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K /
    (2 ^ nrRealPlaces K * 4 ^ nrComplexPlaces K)

theorem degree_lt_re_degree_mul {s : ℂ} (hs : 1 < s.re) :
    (Module.finrank ℚ K : ℝ) < ((Module.finrank ℚ K : ℂ)*s).re := by
  simpa only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, mul_one] using
    mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)) :
      0 < (Module.finrank ℚ K : ℝ))

/-- Every integral summand has the same completion factor. -/
theorem normalized_integral_Λ (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) :
    (radialJacobian K : ℂ) * (normalizedPair (FractionalIdeal.mk0 K J)).Λ ((Module.finrank ℚ K : ℂ)*s) =
      characterMellinFactor K s * LSeries (fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)) s := by
  let I := FractionalIdeal.mk0 K J
  let z := (Module.finrank ℚ K : ℂ)*s
  have hnorm : (scale I : ℂ)^(-z) * (Ideal.absNorm J.val : ℂ)^(-s) =
      (Real.sqrt |(discr K : ℝ)| : ℂ)^s := by
    simpa only [I, z, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
      ofReal_natCast] using normalized_arithmetic_factor K I s
  rw [normalizedPair_Λ _ (degree_lt_re_degree_mul K hs), mul_left_comm,
    theta_eq_classMellinValue K J hs]
  unfold classMellinValue characterMellinFactor
  rw [← hnorm]
  dsimp only [I, z]
  ring

/-- In the half-plane of convergence the entire sign-character transform equals the
ordinary signed Dirichlet series completed with the discriminant and Deligne factors. -/
theorem characterPair_eq_classLSeries (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    (radialJacobian K : ℂ) * (characterPair K χ hχ).Λ ((Module.finrank ℚ K : ℂ)*s) =
      characterMellinFactor K s * classLSeries K χ s := by
  rw [characterPair_Λ_eq_sum K χ hχ (degree_lt_re_degree_mul K hs), classLSeries_eq_sum K χ hs]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  rw [mul_left_comm, classPair, normalized_integral_Λ K (classIdeal K C) hs, classIdeal_class,
    mul_left_comm]

end Proofs.Beal.ElevenWeilCharacterMellin
