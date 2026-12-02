module

public import Proofs.Beal.ElevenWeilRadialInversion
public import Proofs.Beal.ElevenWeilUnitUnfolding

/-! # Reflection of the logarithmic-unit fundamental domain -/

@[expose] public section
namespace Proofs.Beal.ElevenWeilUnitReflection

open MeasureTheory NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open ElevenWeilUnitUnfolding ElevenWeilThetaUnits ElevenWeilRadialInversion
open scoped Classical nonZeroDivisors NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Negation carries the half-open unit parallelepiped to a fundamental domain for the
same lattice and ordinary coordinate Lebesgue measure. -/
theorem reflected_fundamentalDomain (K : Type*) [Field K] [NumberField K] :
    IsAddFundamentalDomain (unitLattice K) ((fun z : logSpace K => -z) '' unitDomain K) volume := by
  have h : IsAddFundamentalDomain (unitLattice K) (unitDomain K) volume :=
    ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  apply h.image_of_equiv (Equiv.neg (logSpace K))
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving (Equiv.neg (unitLattice K))
  intro l z
  change -(-(l : logSpace K) + z) = (l : logSpace K) + -z
  abel

/-- A periodic theta function has the same unit-domain average after reflecting the
shape. The radius is arbitrary. -/
theorem integral_thetaLog_neg (I : FractionalIdeal (𝓞 K)⁰ K) (r : ℝ) :
    (∫ z in unitDomain K, thetaLog I r (-z)) = ∫ z in unitDomain K, thetaLog I r z := by
  let : Countable (unitLattice K) := (basisUnitLattice K).repr.toEquiv.countable_iff.mpr inferInstance
  let : MeasurableVAdd (unitLattice K) (logSpace K) :=
    (inferInstance : MeasurableVAdd (unitLattice K).toAddSubgroup (logSpace K))
  let : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    (inferInstance : VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  have h : IsAddFundamentalDomain (unitLattice K) (unitDomain K) volume :=
    ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  calc
    _ = ∫ z in (fun t : logSpace K => -t) '' unitDomain K, thetaLog I r z :=
      ((Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_image_emb
        (Homeomorph.neg _).isClosedEmbedding.measurableEmbedding _ _).symm
    _ = _ := (reflected_fundamentalDomain K).setIntegral_eq h fun l z => by
      change thetaLog I r ((l : logSpace K) + z) = thetaLog I r z
      rw [add_comm, thetaLog_add_mem I r z l l.property]

/-- Arithmetic-dual inversion with both theta integrals over the same unit domain and
the same unreflected Lebesgue coordinates. -/
theorem unitDomain_inversion (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {r : ℝ} (hr : 0 < r) :
    (∫ z in unitDomain K, thetaLog I.val (1/r) z) = (r^Module.finrank ℚ K / idealFactor I) *
      ∫ z in unitDomain K, thetaLog (dualIdeal I) r z := by
  rw [integral_thetaLog_inv I hr, integral_thetaLog_neg]

end Proofs.Beal.ElevenWeilUnitReflection
