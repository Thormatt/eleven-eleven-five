module

public import Proofs.Beal.ElevenWeilUnitOrbits
public import Proofs.Beal.ElevenWeilUnitParameters
public import Proofs.Beal.ElevenWeilPlaceScaling
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.NumberTheory.NumberField.Units.Regulator

/-! # Unfolding the nonzero ideal theta integral over the logarithmic unit lattice -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilUnitUnfolding

open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open ElevenWeilUnitOrbits ElevenWeilUnitParameters ElevenWeilPlaceScaling
open scoped Classical nonZeroDivisors ENNReal NumberField

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K

/-- The actual place Gaussian at radial scale r and logarithmic unit parameter z. -/
def gaussian (r : ℝ) (z : logSpace K) (x : K) : ℝ≥0∞ :=
  ENNReal.ofReal (placeGaussian (fun w => r * normalizedScale z w) x)

/-- Sum over all nonzero algebraic integers in J, counting each element once. -/
def nonzeroTheta (J : (Ideal O)⁰) (r : ℝ) (z : logSpace K) : ℝ≥0∞ :=
  ∑' x : Element K J, gaussian K r z (x : O)

/-- The standard half-open fundamental parallelepiped from Dirichlet's unit lattice basis. -/
def unitDomain : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))

/-- With ordinary coordinate Lebesgue measure, this domain has volume equal to the regulator. -/
theorem unitDomain_volume : volume.real (unitDomain K) = regulator K :=
  (ZLattice.covolume_eq_measure_fundamentalDomain (unitLattice K) volume
    (ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume)).symm

theorem gaussian_continuous (x : K) :
    Continuous (fun rz : ℝ × logSpace K => gaussian K rz.1 rz.2 x) := by
  unfold gaussian placeGaussian
  have h (w : InfinitePlace K) : Continuous (fun rz : ℝ × logSpace K => normalizedScale rz.2 w) :=
    (continuous_normalizedScale w).comp continuous_snd
  apply ENNReal.continuous_ofReal.comp
  fun_prop

/-- Under the orbit parametrization, multiplication by the chosen unit translates log-space. -/
theorem gaussian_orbitEquiv_symm (J : (Ideal O)⁰) (r : ℝ) (z : logSpace K)
    (c : idealSet K J) (l : unitLattice K) :
    gaussian K r z (((orbitEquiv K J).symm (c,l) : Element K J) : O) =
      gaussian K r ((l : logSpace K) + z) (coneElement K J c : O) := by
  have h : ((((orbitEquiv K J).symm (c,l) : Element K J) : O) : K) =
      (chosenUnit K l : K) * ((coneElement K J c : O) : K) := by
    change (((chosenUnit K l : O) * (coneElement K J c : O) : O) : K) = _
    exact map_mul (algebraMap O K) _ _
  have hl (w : InfinitePlace K) : normalizedScale (l : logSpace K) w = w (chosenUnit K l : K) := by
    rw [← log_chosenUnit K l, normalizedScale_unit]
  simp only [gaussian, placeGaussian, h, normalizedScale_add, hl, map_mul]
  congr 3
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Tonelli unfolding at fixed radial scale over any fundamental domain. -/
theorem lintegral_nonzeroTheta_eq (J : (Ideal O)⁰) (r : ℝ) (D : Set (logSpace K))
    (hD : IsAddFundamentalDomain (unitLattice K) D volume) :
    (∫⁻ z in D, nonzeroTheta K J r z) =
      ∑' c : idealSet K J, ∫⁻ z, gaussian K r z (coneElement K J c : O) := by
  let : Countable O := (Module.Free.chooseBasis ℤ O).repr.toEquiv.countable_iff.mpr inferInstance
  let : Countable (unitLattice K) := (basisUnitLattice K).repr.toEquiv.countable_iff.mpr inferInstance
  let : MeasurableVAdd (unitLattice K) (logSpace K) :=
    (inferInstance : MeasurableVAdd (unitLattice K).toAddSubgroup (logSpace K))
  let : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    (inferInstance : VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  let term (x : Element K J) := ∫⁻ z in D, gaussian K r z (x : O)
  calc
    _ = ∑' x, term x := by
      unfold nonzeroTheta term
      apply lintegral_tsum
      intro x
      exact ((gaussian_continuous K (x : O)).comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
    _ = ∑' p : idealSet K J × unitLattice K, term ((orbitEquiv K J).symm p) :=
      ((orbitEquiv K J).symm.tsum_eq term).symm
    _ = ∑' c : idealSet K J, ∑' l : unitLattice K,
          ∫⁻ z in D, gaussian K r ((l : logSpace K)+z) (coneElement K J c : O) := by
      rw [tsum_prod']
      simp only [term, gaussian_orbitEquiv_symm]
    _ = _ := tsum_congr fun c =>
      (hD.lintegral_eq_tsum'' (fun z => gaussian K r z (coneElement K J c : O))).symm

/-- The actual Dirichlet unit basis discharges the fundamental-domain assumption. -/
theorem lintegral_unitDomain (J : (Ideal O)⁰) (r : ℝ) :
    (∫⁻ z in unitDomain K, nonzeroTheta K J r z) =
      ∑' c : idealSet K J, ∫⁻ z, gaussian K r z (coneElement K J c : O) :=
  lintegral_nonzeroTheta_eq K J r _ (ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume)

end Proofs.Beal.ElevenWeilUnitUnfolding
