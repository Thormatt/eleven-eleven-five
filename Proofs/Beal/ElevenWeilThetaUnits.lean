module

public import Proofs.Beal.ElevenWeilPlaceScaling
public import Proofs.Beal.ElevenWeilUnitParameters

/-! # Unit periodicity of the ideal theta sum

Multiplication by an integer-ring unit permutes the terms of the series. Its
logarithmic place scalings therefore give a function on the quotient by the
Dirichlet unit lattice, for each fixed radial parameter.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilThetaUnits

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem ElevenWeilPlaceScaling ElevenWeilUnitParameters
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- Multiplying the argument changes every scale by its absolute value at that place. -/
theorem placeGaussian_mul (t : InfinitePlace K → ℝ) (u x : K) :
    placeGaussian (fun w => t w * w u) x = placeGaussian t (u*x) := by
  unfold placeGaussian
  simp only [map_mul, mul_assoc]

/-- The theta sum over the fractional ideal in place coordinates. -/
noncomputable def thetaPlace (I : FractionalIdeal (𝓞 K)⁰ K) (t : InfinitePlace K → ℝ) : ℝ :=
  ∑' x : I, placeGaussian t (x : K)

/-- The action of an actual unit on the place scales preserves the theta sum on each ideal. -/
theorem theta_place_unit (I : FractionalIdeal (𝓞 K)⁰ K) (t : InfinitePlace K → ℝ) (u : (𝓞 K)ˣ) :
    thetaPlace I (fun w => t w * w (u : K)) = thetaPlace I t := by
  let J : Submodule (𝓞 K) K := I
  let e : J ≃ₗ[𝓞 K] J := LinearEquiv.smulOfUnit u
  have he (x : J) : (e x : K) = (u : K) * (x : K) := rfl
  unfold thetaPlace
  simp_rw [placeGaussian_mul]
  change (∑' x : J, placeGaussian t ((u : K) * (x : K))) = ∑' x : J, placeGaussian t (x : K)
  simp_rw [← he]
  exact e.toEquiv.tsum_eq (fun x : J => placeGaussian t (x : K))

/-- The ideal theta sum at a common radial scale and a normalized logarithmic shape. -/
noncomputable def thetaLog (I : FractionalIdeal (𝓞 K)⁰ K) (r : ℝ) (z : logSpace K) : ℝ :=
  thetaPlace I fun w => r * normalizedScale z w

theorem thetaLog_add_unit (I : FractionalIdeal (𝓞 K)⁰ K) (r : ℝ) (z : logSpace K)
    (u : (𝓞 K)ˣ) :
    thetaLog I r (z + logEmbedding K (Additive.ofMul u)) = thetaLog I r z := by
  unfold thetaLog
  simp_rw [normalizedScale_add, normalizedScale_unit, ← mul_assoc]
  exact theta_place_unit I _ u

/-- Translation by every vector in the actual unit lattice fixes the radial theta series. -/
theorem thetaLog_add_mem (I : FractionalIdeal (𝓞 K)⁰ K) (r : ℝ) (z d : logSpace K)
    (hd : d ∈ unitLattice K) : thetaLog I r (z + d) = thetaLog I r z := by
  obtain ⟨u, _, rfl⟩ := hd
  exact thetaLog_add_unit I r z u.toMul

/-- The theta function defined on the logarithmic unit torus. -/
noncomputable def quotientTheta (I : FractionalIdeal (𝓞 K)⁰ K) (r : ℝ) :
    logSpace K ⧸ (unitLattice K).toAddSubgroup → ℝ :=
  Quotient.lift (thetaLog I r) fun z z' h => by
    have hd : -z + z' ∈ unitLattice K := QuotientAddGroup.leftRel_apply.mp h
    simpa [← add_assoc] using (thetaLog_add_mem I r z (-z+z') hd).symm

@[simp] theorem quotientTheta_mk (I : FractionalIdeal (𝓞 K)⁰ K) (r : ℝ) (z : logSpace K) :
    quotientTheta I r (QuotientAddGroup.mk z) = ∑' x : I, placeGaussian (fun w => r * normalizedScale z w) (x : K) := rfl

end Proofs.Beal.ElevenWeilThetaUnits
