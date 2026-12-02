module

public import Proofs.Beal.ElevenWeilDualMellin
public import Proofs.Beal.ElevenWeilCharacterMellin
public import Proofs.Beal.ElevenWeilFractionalMellin
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! # The different and the functional equation of an ordinary sign character -/

@[expose] public noncomputable section
namespace Proofs.Beal.ElevenWeilDualCharacter

open NumberField Set Filter
open ElevenWeilDualMellin ElevenWeilIdealFEPair ElevenWeilRadialInversion ElevenWeilClassSeries
open scoped Classical nonZeroDivisors Topology

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K
local notation "FI" => FractionalIdeal O⁰ K

/-- The nonzero different as a fractional-ideal unit. -/
def differentUnit : FIˣ :=
  FractionalIdeal.mk0 K ⟨differentIdeal ℤ O, mem_nonZeroDivisors_iff_ne_zero.mpr differentIdeal_ne_bot⟩

/-- The ordinary class of the absolute different. -/
def differentClass : ClassGroup O := ClassGroup.mk K (differentUnit K)

/-- The involution on classes indexing the partial zeta functions. -/
def dualClass (C : ClassGroup O) : ClassGroup O := differentClass K * C⁻¹

theorem dualClass_involutive : Function.Involutive (dualClass K) := by
  intro C
  simp [dualClass, mul_comm, mul_left_comm]

/-- The dual fractional ideal represents the predicted inverse Dirichlet-series class. -/
theorem dualUnit_class (I : FIˣ) :
    (ClassGroup.mk K (dualUnit I))⁻¹ = dualClass K (ClassGroup.mk K I)⁻¹ := by
  have h : dualUnit I = (differentUnit K)⁻¹ * I⁻¹ := by
    apply Units.ext
    simp [dualUnit, dualIdeal, differentUnit]
  simp [h, dualClass, differentClass, mul_comm]

/-- The sign at an inverse equals the sign at the original class. -/
theorem complexSign_dualClass (χ : ClassGroup O →* ℤˣ) (C : ClassGroup O) :
    complexSign K χ (dualClass K C) =
      complexSign K χ (differentClass K) * complexSign K χ C := by
  rw [dualClass, map_mul]
  congr 1
  change ((χ C⁻¹ : ℤ) : ℂ) = ((χ C : ℤ) : ℂ)
  rw [map_inv, Int.units_inv_eq_self]

/-- Reindex any finite partial-class sum by the actual arithmetic-dual involution. -/
theorem dualClass_sum (χ : ClassGroup O →* ℤˣ) (f : ClassGroup O → ℂ) :
    ∑ C, complexSign K χ C * f (dualClass K C) =
      complexSign K χ (differentClass K) * ∑ C, complexSign K χ C * f C := by
  let e : ClassGroup O ≃ ClassGroup O :=
    ⟨dualClass K, dualClass K, dualClass_involutive K, dualClass_involutive K⟩
  calc
    _ = ∑ C, (fun D => complexSign K χ (dualClass K D) * f D) (e C) := by
      apply Finset.sum_congr rfl
      intro C _
      change _ = complexSign K χ (dualClass K (dualClass K C)) * f (dualClass K C)
      rw [dualClass_involutive K C]
    _ = ∑ C, complexSign K χ (dualClass K C) * f C :=
      e.sum_comp (fun D => complexSign K χ (dualClass K D) * f D)
    _ = _ := by simp only [complexSign_dualClass, Finset.mul_sum, mul_assoc]

/-- The norm of the different-dual makes the ideal factor reciprocal. -/
theorem idealFactor_dualUnit (I : FIˣ) : idealFactor (dualUnit I) = (idealFactor I)⁻¹ := by
  have hN : (FractionalIdeal.absNorm (dualUnit I).val : ℝ) =
      |(discr K : ℝ)|⁻¹ * (FractionalIdeal.absNorm I.val : ℝ)⁻¹ := by
    change ((FractionalIdeal.absNorm ((differentIdeal ℤ O : FI)⁻¹ * I.val⁻¹) : ℚ) : ℝ) = _
    rw [map_mul, map_inv₀, map_inv₀, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K O]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
  let t := Real.sqrt |(discr K : ℝ)|
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))).ne'
  have ht₂ : t^2 = |(discr K : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  change (FractionalIdeal.absNorm (dualUnit I).val : ℝ) * t =
    ((FractionalIdeal.absNorm I.val : ℝ) * t)⁻¹
  rw [hN, ← ht₂, mul_inv_rev, mul_comm t⁻¹]
  field_simp [ht]

open ElevenWeilCharacterPair ElevenWeilCharacterMellin ElevenWeilFractionalMellin
open ElevenWeilNormalizedPair ElevenWeilRadialMeasure

/-- At the reciprocal normalized scale the symmetric transform belongs to the actual dual. -/
theorem normalized_symm_eq_dual (I : FIˣ) {z : ℂ} (hz : (Module.finrank ℚ K : ℝ) < z.re) :
    (normalizedPair I).symm.Λ z = (normalizedPair (dualUnit I)).Λ z := by
  have ha : scale (dualUnit I) = (scale I)⁻¹ := by
    simp only [scale, idealFactor_dualUnit, Real.inv_rpow (idealFactor_pos I).le]
  rw [normalizedPair_symm_Λ I hz, symm_eq_dual_of_re_gt I hz, normalizedPair_Λ _ hz, ha]

/-- The common completion factor for every fractional ideal. Only its class enters the series. -/
theorem normalized_fractional_Λ (I : FIˣ) {s : ℂ} (hs : 1 < s.re) :
    (radialJacobian K : ℂ) * (normalizedPair I).Λ ((Module.finrank ℚ K : ℂ)*s) =
      characterMellinFactor K s *
        LSeries (fun n => (classCount K (ClassGroup.mk K I)⁻¹ n : ℂ)) s := by
  rw [normalizedPair_Λ I (degree_lt_re_degree_mul K hs), mul_left_comm,
    theta_eq_fractional_class_series K I hs, ← mul_assoc, normalized_arithmetic_factor K I s]
  unfold characterMellinFactor classGammaSeries
  ring

/-- The symmetric summand for a class equals the forward summand indexed by its dual class. -/
theorem classPair_symm_eq_dualClass (C : ClassGroup O) {s : ℂ} (hs : 1 < s.re) :
    (classPair K C).symm.Λ ((Module.finrank ℚ K : ℂ)*s) =
      (classPair K (dualClass K C)).Λ ((Module.finrank ℚ K : ℂ)*s) := by
  have hJac : (radialJacobian K : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold radialJacobian
    have := Module.finrank_pos (R := ℚ) (M := K)
    positivity
  apply mul_left_cancel₀ hJac
  unfold classPair
  rw [normalized_symm_eq_dual K _ (degree_lt_re_degree_mul K hs),
    normalized_fractional_Λ K _ hs, normalized_integral_Λ K _ hs,
    dualUnit_class, ClassGroup.mk_mk0, classIdeal_class, classIdeal_class]

/-- On the right half-plane the dual transform of a sign character gains its value on the different. -/
theorem character_symm_of_re_gt (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    (characterPair K χ hχ).symm.Λ ((Module.finrank ℚ K : ℂ)*s) =
      complexSign K χ (differentClass K) * (characterPair K χ hχ).Λ ((Module.finrank ℚ K : ℂ)*s) := by
  rw [characterPair_symm_Λ_eq_sum K χ hχ (degree_lt_re_degree_mul K hs),
    characterPair_Λ_eq_sum K χ hχ (degree_lt_re_degree_mul K hs)]
  simp_rw [classPair_symm_eq_dualClass K _ hs]
  exact dualClass_sum K χ (fun C => (classPair K C).Λ ((Module.finrank ℚ K : ℂ)*s))

/-- The sign-character functional equation at every complex argument in the Dirichlet variable. -/
theorem character_functional_equation (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) (s : ℂ) :
    (characterPair K χ hχ).Λ ((Module.finrank ℚ K : ℂ)*(1-s)) =
      complexSign K χ (differentClass K) * (characterPair K χ hχ).Λ ((Module.finrank ℚ K : ℂ)*s) := by
  let d : ℂ := Module.finrank ℚ K
  let P := characterPair K χ hχ
  have hscale : Differentiable ℂ (fun z : ℂ => d*z) := by fun_prop
  have hf : Differentiable ℂ (fun z : ℂ => P.symm.Λ (d*z)) :=
    (isStrongFEPair_symm.mpr (characterPair_strong K χ hχ)).differentiable_Λ.comp hscale
  have hprimal : Differentiable ℂ (fun z : ℂ => P.Λ (d*z)) :=
    (characterPair_entire K χ hχ).comp hscale
  have hg : Differentiable ℂ (fun z : ℂ => complexSign K χ (differentClass K) * P.Λ (d*z)) := by
    fun_prop
  have hev : (fun z : ℂ => P.symm.Λ (d*z)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => complexSign K χ (differentClass K) * P.Λ (d*z)) := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact character_symm_of_re_gt K χ hχ hz
  have he := hf.differentiableOn.analyticOnNhd isOpen_univ |>.eq_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) hev
  change P.Λ (d*(1-s)) = _
  rw [mul_sub, mul_one]
  exact (characterPair_reflection K χ hχ (d*s)).trans (congrFun he s)

end Proofs.Beal.ElevenWeilDualCharacter
