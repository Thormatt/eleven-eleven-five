module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone

/-! # Unit-lattice reindexing of the nonzero elements of an integral ideal -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilUnitOrbits

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors NumberField

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K

/-- Nonzero algebraic integers belonging to the given ideal. -/
abbrev Element (J : (Ideal O)⁰) := {x : O // x ∈ J.1 ∧ x ≠ 0}

/-- The logarithmic lattice coordinate of a unit. -/
def unitCoordinate (u : Oˣ) : unitLattice K := ⟨logEmbedding K (Additive.ofMul u), u, trivial, rfl⟩

theorem unitCoordinate_surjective : Function.Surjective (unitCoordinate K) := by
  rintro ⟨l, u, _, rfl⟩
  exact ⟨u, rfl⟩

/-- A chosen unit above each point of the logarithmic lattice. -/
def chosenUnit (l : unitLattice K) : Oˣ := (unitCoordinate_surjective K l).choose

theorem log_chosenUnit (l : unitLattice K) :
    logEmbedding K (Additive.ofMul (chosenUnit K l)) = l.1 :=
  congrArg Subtype.val (unitCoordinate_surjective K l).choose_spec

/-- The algebraic integer represented by a point of the ideal's fundamental cone. -/
def coneElement (J : (Ideal O)⁰) (c : idealSet K J) : Element K J :=
  ⟨preimageOfMemIntegerSet (idealSetMap K J c), preimage_of_IdealSetMap K J c,
    mem_nonZeroDivisors_iff_ne_zero.mp (preimageOfMemIntegerSet (idealSetMap K J c)).property⟩

theorem embed_coneElement (J : (Ideal O)⁰) (c : idealSet K J) :
    mixedEmbedding K (coneElement K J c : O) = c.1 :=
  mixedEmbedding_preimageOfMemIntegerSet (idealSetMap K J c)

/-- Reconstruct the element by multiplying the cone representative by the chosen unit. -/
def fromCone (J : (Ideal O)⁰) (v : idealSet K J × unitLattice K) : Element K J :=
  ⟨(chosenUnit K v.2 : O) * (coneElement K J v.1 : O),
    J.1.mul_mem_left _ (coneElement K J v.1).property.1,
    mul_ne_zero (chosenUnit K v.2).ne_zero (coneElement K J v.1).property.2⟩

theorem embed_fromCone (J : (Ideal O)⁰) (c : idealSet K J) (l : unitLattice K) :
    mixedEmbedding K (fromCone K J (c,l) : O) = chosenUnit K l • c.1 := by
  rw [← embed_coneElement K J c]
  exact (unit_smul_eq_iff_mul_eq.mpr rfl).symm

private theorem embed_injective {J : (Ideal O)⁰} :
    Function.Injective (fun x : Element K J => mixedEmbedding K (x : O)) := by
  intro x y h
  exact Subtype.ext (RingOfIntegers.ext ((mixedEmbedding_injective K) h))

theorem fromCone_injective (J : (Ideal O)⁰) : Function.Injective (fromCone K J) := by
  rintro ⟨c,l⟩ ⟨d,m⟩ h
  have he := congrArg (fun x : Element K J => mixedEmbedding K (x : O)) h
  change mixedEmbedding K (fromCone K J (c,l) : O) = mixedEmbedding K (fromCone K J (d,m) : O) at he
  rw [embed_fromCone, embed_fromCone] at he
  have hcd : ((chosenUnit K m)⁻¹ * chosenUnit K l) • c.1 = d.1 := by
    rw [mul_smul, he, inv_smul_smul]
  have htor := (unit_smul_mem_iff_mem_torsion c.property.1 _).mp (hcd ▸ d.property.1)
  have hz := logEmbedding_eq_zero_iff.mpr htor
  rw [ofMul_mul, ofMul_inv, map_add, map_neg, log_chosenUnit, log_chosenUnit] at hz
  have hcoord : l = m := Subtype.ext <| calc
    l.1 = m.1 + (-m.1 + l.1) := by abel
    _ = m.1 := by rw [hz, add_zero]
  subst m
  rw [inv_mul_cancel, one_smul] at hcd
  exact Prod.ext (Subtype.ext hcd) rfl

theorem fromCone_surjective (J : (Ideal O)⁰) : Function.Surjective (fromCone K J) := by
  intro x
  let y := mixedEmbedding K ((x : O) : K)
  have hy : mixedEmbedding.norm y ≠ 0 := by
    intro hz
    have h : y = 0 :=
      (mixedEmbedding.norm_eq_zero_iff' (K := K) (x := y) ⟨((x : O) : K), rfl⟩).mp hz
    apply x.property.2
    apply RingOfIntegers.ext
    apply mixedEmbedding_injective K
    simpa only [y, map_zero] using h
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hy
  let l := unitCoordinate K u⁻¹
  let v := chosenUnit K l
  have hv : logEmbedding K (Additive.ofMul v⁻¹) = logEmbedding K (Additive.ofMul u) := by
    simp only [v, ofMul_inv, map_neg, log_chosenUnit, l, unitCoordinate, neg_neg]
  have hc : v⁻¹ • y ∈ fundamentalCone K := by
    constructor
    · rw [Set.mem_preimage, logMap_unit_smul _ hy, hv, ← logMap_unit_smul _ hy]
      exact hu.1
    · simpa only [Set.mem_ofPred_eq, norm_unit_smul] using hy
  let c : idealSet K J := ⟨v⁻¹ • y, mem_idealSet.mpr ⟨hc, (v⁻¹ : Oˣ) * (x : O),
    J.1.mul_mem_left _ x.property.1, (unit_smul_eq_iff_mul_eq.mpr rfl).symm⟩⟩
  refine ⟨(c,l), embed_injective K ?_⟩
  change mixedEmbedding K (fromCone K J (c,l) : O) = y
  rw [embed_fromCone]
  exact smul_inv_smul v y

/-- Reindex all the nonzero elements of J by cone points and log-lattice translates. -/
def orbitEquiv (J : (Ideal O)⁰) : Element K J ≃ idealSet K J × unitLattice K :=
  (Equiv.ofBijective (fromCone K J) ⟨fromCone_injective K J, fromCone_surjective K J⟩).symm

theorem embed_orbitEquiv_symm (J : (Ideal O)⁰) (c : idealSet K J) (l : unitLattice K) :
    mixedEmbedding K (((orbitEquiv K J).symm (c,l)) : O) = chosenUnit K l • c.1 :=
  embed_fromCone K J c l

end Proofs.Beal.ElevenWeilUnitOrbits
