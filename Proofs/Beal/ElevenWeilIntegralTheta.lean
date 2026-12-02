module

public import Proofs.Beal.ElevenWeilThetaContinuity
public import Proofs.Beal.ElevenWeilUnitUnfolding

/-! # The nonnegative unit-domain integral of an integral-ideal theta series

The nonzero algebraic integers of an integral ideal give exactly the nonzero
elements of its associated fractional ideal. Removing the zero Gaussian
subtracts one at each shape and hence the regulator after integration.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilIntegralTheta

open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open ElevenWeilUnitOrbits ElevenWeilUnitUnfolding ElevenWeilThetaUnits ElevenWeilThetaContinuity
open ElevenWeilIdealDecay ElevenWeilPlaceScaling ElevenWeilUnitParameters
open scoped Classical nonZeroDivisors ENNReal

variable (K : Type*) [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰)

/-- The two nonzero-element index sets, with unchanged underlying field element. -/
noncomputable def elementEquiv :
    Element K J ≃ {x : (FractionalIdeal.mk0 K J).val // (x : K) ≠ 0} := by
  let f (x : Element K J) : {y : (FractionalIdeal.mk0 K J).val // (y : K) ≠ 0} :=
    ⟨⟨(x.val : K), (FractionalIdeal.mem_coeIdeal _).mpr ⟨x.val, x.property.1, rfl⟩⟩,
      fun h => x.property.2 (Subtype.ext h)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun v => (v.val : K)) h))
  · intro y
    obtain ⟨x, hx, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp y.val.property
    have hne : x ≠ 0 := by
      intro hz
      apply y.property
      rw [← he, hz, map_zero]
    exact ⟨⟨x,hx,hne⟩, Subtype.ext (Subtype.ext he)⟩

/-- Pointwise equality after removing the zero term and passing to the nonnegative reals. -/
theorem nonzeroTheta_eq_ofReal {r : ℝ} (hr : 0 < r) (z : logSpace K) :
    nonzeroTheta K J r z = ENNReal.ofReal (thetaLog (FractionalIdeal.mk0 K J).val r z - 1) := by
  let I := FractionalIdeal.mk0 K J
  let F (x : {y : I.val // (y : K) ≠ 0}) :=
    placeGaussian (fun w => r * normalizedScale z w) (x.val : K)
  calc
    _ = ∑' x, ENNReal.ofReal (F x) := (elementEquiv K J).tsum_eq (fun x => ENNReal.ofReal (F x))
    _ = ENNReal.ofReal (∑' x, F x) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_nonzero_theta I z hr)).symm
    _ = _ := by rw [thetaLog_eq_one_add I hr, add_sub_cancel_left]

private theorem unitDomain_identity {r : ℝ} (hr : 0 < r) :
    (∫⁻ z in unitDomain K, nonzeroTheta K J r z) =
      ENNReal.ofReal ((∫ z in unitDomain K, thetaLog (FractionalIdeal.mk0 K J).val r z) - regulator K) ∧
      0 ≤ (∫ z in unitDomain K, thetaLog (FractionalIdeal.mk0 K J).val r z) - regulator K := by
  let I := FractionalIdeal.mk0 K J
  have hθ : Continuous (thetaLog I.val r) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hc := (continuousOn_thetaLog I).continuousAt
      (x := (r, z)) (isOpen_lt continuous_const continuous_fst |>.mem_nhds hr)
    exact hc.comp (continuousAt_const.prodMk continuousAt_id)
  have hInt (f : logSpace K → ℝ) (hf : Continuous f) :
      IntegrableOn f (unitDomain K) := by
    have hD : Bornology.IsBounded (unitDomain K) := ZSpan.fundamentalDomain_isBounded _
    exact (hf.continuousOn.integrableOn_compact hD.isCompact_closure).mono_set subset_closure
  have h₁ := hInt (fun _ => (1 : ℝ)) continuous_const
  have hθ₁ : ∀ z, 0 ≤ thetaLog I.val r z - 1 := by
    intro z
    rw [thetaLog_eq_one_add I hr, add_sub_cancel_left]
    exact tsum_nonneg fun _ => (Real.exp_pos _).le
  have hdiff : (∫ z in unitDomain K, thetaLog I.val r z - 1) =
      (∫ z in unitDomain K, thetaLog I.val r z) - regulator K := by
    calc
      _ = (∫ z in unitDomain K, thetaLog I.val r z) - ∫ _ in unitDomain K, (1 : ℝ) :=
        integral_sub (hInt _ hθ) h₁
      _ = _ := by rw [setIntegral_const, unitDomain_volume, smul_eq_mul, mul_one]
  constructor
  · calc
      _ = ∫⁻ z in unitDomain K, ENNReal.ofReal (thetaLog I.val r z - 1) := by
        simp only [nonzeroTheta_eq_ofReal K J hr, I]
      _ = ENNReal.ofReal (∫ z in unitDomain K, thetaLog I.val r z - 1) :=
        (ofReal_integral_eq_lintegral_ofReal (f := fun z => thetaLog I.val r z - 1)
          ((hInt _ hθ).sub h₁) (Filter.Eventually.of_forall hθ₁)).symm
      _ = _ := congrArg ENNReal.ofReal hdiff
  · rw [← hdiff]
    exact integral_nonneg hθ₁

/-- The nonzero theta integral of B121 equals the full real theta average minus the regulator. -/
theorem lintegral_nonzeroTheta_unitDomain {r : ℝ} (hr : 0 < r) :
    (∫⁻ z in unitDomain K, nonzeroTheta K J r z) =
      ENNReal.ofReal ((∫ z in unitDomain K, thetaLog (FractionalIdeal.mk0 K J).val r z) - regulator K) :=
  (unitDomain_identity K J hr).1

/-- The ordinary real identity, using nonnegativity of the full average minus the regulator. -/
theorem toReal_lintegral_nonzeroTheta_unitDomain {r : ℝ} (hr : 0 < r) :
    (∫⁻ z in unitDomain K, nonzeroTheta K J r z).toReal =
      (∫ z in unitDomain K, thetaLog (FractionalIdeal.mk0 K J).val r z) - regulator K := by
  rw [lintegral_nonzeroTheta_unitDomain K J hr, ENNReal.toReal_ofReal (unitDomain_identity K J hr).2]

end Proofs.Beal.ElevenWeilIntegralTheta
