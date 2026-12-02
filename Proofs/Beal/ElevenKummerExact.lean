module

public import Proofs.Beal.ElevenMumfordKummer
public import Proofs.Beal.ElevenReducedHalving
public import Proofs.Beal.ElevenMumfordForm
public import Proofs.Beal.ElevenMumfordReduce

/-! # Exactness of the C3 ideal-class Kummer map at doubling

The normalized Mumford value is computed in the absolute descent field.
A square root there transports through the branch-field equivalence and
supplies the reduced-ideal halving theorem.
-/

@[expose] public section

namespace Proofs.Beal.ElevenKummerExact

open Polynomial ElevenAffineRing ElevenMumfordKummer ElevenReducedHalving
open ElevenKummerHom ElevenSelmerUnits
open scoped nonZeroDivisors

local notation "F" => branchPolynomial elevenCurveConstant
local notation "A" => CoordinateRing elevenCurveConstant

local instance : Fact (Irreducible F) := ⟨elevenCurve_quintic_irreducible⟩
local instance : IsDedekindDomain A :=
  ElevenAffineDedekind.isDedekindDomain _ elevenCurve_quintic_irreducible.squarefree
    elevenCurve_quintic_irreducible.not_isUnit

/-- A square class squared is the identity. -/
theorem squareClass_pow_two {L : Type*} [Field L] (x : SquareClass L) : x ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := (QuotientGroup.mk'_surjective _) x
  exact (map_pow (squareClass L) u 2).symm.trans ((QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩)

/-- All squares of ideal classes lie in the Kummer kernel. -/
theorem elevenKummerHom_eq_one_of_isSquare {M : ClassGroup A} (h : IsSquare M) :
    elevenKummerHom M = 1 := by
  obtain ⟨N, rfl⟩ := h
  rw [← pow_two, map_pow, squareClass_pow_two]

/-- Triviality of the image square class under a field equivalence gives a square in the source. -/
theorem isSquare_of_squareClass_equiv_eq_one {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (u : Kˣ) (h : squareClass L (Units.map e.toMonoidHom u) = 1) :
    IsSquare (u : K) := by
  obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp h
  change z^2 = Units.map e.toMonoidHom u at hz
  have hval := congrArg (fun y : Lˣ => e.symm (y : L)) hz
  change e.symm ((z : L)^2) = e.symm (e (u : K)) at hval
  rw [map_pow, e.symm_apply_apply] at hval
  exact ⟨e.symm (z : L), by simpa only [pow_two] using hval.symm⟩

/-- The square class of a reduced representative is computed by evaluating its first
polynomial in the absolute descent field. -/
theorem reduced_kummer_value {u v : ElevenRealField[X]} (hu : u.Monic)
    (hd : u.natDegree ≤ 2) (hv : u ∣ F - v^2) :
    elevenKummerHom (ClassGroup.mk0 (mumfordNonzero F u v hu.ne_zero)) =
      squareClass ElevenSelmerField (Units.map elevenCurveRootEquiv.toRingHom.toMonoidHom
        (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero)) := by
  have degF : natDegree F = 5 := natDegree_X_pow_sub_C (n := 5) _
  have hdF : u.natDegree < natDegree F := by rw [degF]; omega
  have huv := isCoprime_pair (isCoprime_branch elevenCurve_quintic_irreducible hu.ne_zero hdF) hv
  exact mumfordKummerTo elevenCurveRootEquiv.toRingHom (by norm_num) hu.ne_zero huv hv

/-- On each reduced representative, the kernel of the actual Kummer map consists of squares. -/
theorem reduced_eq_one_iff_isSquare {u v : ElevenRealField[X]} (hu : u.Monic)
    (hd : u.natDegree ≤ 2) (hv : u ∣ F - v^2) :
    elevenKummerHom (ClassGroup.mk0 (mumfordNonzero F u v hu.ne_zero)) = 1 ↔
    IsSquare (ClassGroup.mk0 (mumfordNonzero F u v hu.ne_zero)) := by
  refine ⟨fun h => ?_, elevenKummerHom_eq_one_of_isSquare⟩
  have degF : natDegree F = 5 := natDegree_X_pow_sub_C (n := 5) _
  have hm := reduced_kummer_value hu hd hv
  have hs := isSquare_of_squareClass_equiv_eq_one elevenCurveRootEquiv.toRingEquiv
    (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero) (hm.symm.trans h)
  rw [mumfordUnit_val hu (by omega)] at hs
  exact reduced_class_isSquare (by norm_num) (monic_X_pow_sub_C _ (by decide)) elevenCurve_quintic_irreducible
    degF hu hd hv hs

/-- Every actual affine ideal class has a reduced representative in the convention of the
Kummer value and the signed-ideal halving theorem. -/
theorem exists_reduced_representative (M : ClassGroup A) :
    ∃ (u v : ElevenRealField[X]) (hu : u.Monic), u.natDegree ≤ 2 ∧ v.degree < u.degree ∧
      u ∣ F - v^2 ∧ M = ClassGroup.mk0 (mumfordNonzero F u v hu.ne_zero) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective M
  obtain ⟨h, u, v, hh, hu, hv, hd, hI⟩ :=
    ElevenMumfordForm.exists_mumford_form (I : Ideal A) (nonZeroDivisors.coe_ne_zero I)
  have hM : ClassGroup.mk0 I = ElevenMumfordReduce.mumfordClass elevenCurveConstant u v := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨1, algebraMap ElevenRealField[X] A h, one_ne_zero,
      fun hz => hh (congrArg QuadraticAlgebra.re hz), ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul]
    exact hI
  obtain ⟨p, q, hp, hd', hq, hpq, he⟩ :=
    ElevenMumfordReduce.mumfordClass_normal_form (c := elevenCurveConstant) u v hu hd hv
  exact ⟨p, q, hp, hd', hq, by simpa only [neg_sub] using dvd_neg.mpr hpq, hM.trans he⟩

/-- Every actual Kummer value is the square class of a reduced signed Mumford value. -/
theorem exists_reduced_kummer_value (M : ClassGroup A) :
    ∃ (u v : ElevenRealField[X]) (hu : u.Monic), u.natDegree ≤ 2 ∧ v.degree < u.degree ∧
      u ∣ F - v^2 ∧ elevenKummerHom M =
        squareClass ElevenSelmerField (Units.map elevenCurveRootEquiv.toRingHom.toMonoidHom
          (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero)) := by
  obtain ⟨u, v, hu, hd, hdeg, hv, rfl⟩ := exists_reduced_representative M
  exact ⟨u, v, hu, hd, hdeg, hv, reduced_kummer_value hu hd hv⟩

/-- The kernel of the C3 Kummer map is precisely the squares in the full affine class group. -/
theorem elevenKummerHom_eq_one_iff_isSquare (M : ClassGroup A) :
    elevenKummerHom M = 1 ↔ IsSquare M := by
  obtain ⟨u, v, hu, hd, _, hv, rfl⟩ := exists_reduced_representative M
  exact reduced_eq_one_iff_isSquare hu hd hv

theorem elevenKummerHom_ker :
    elevenKummerHom.ker = (powMonoidHom 2 : ClassGroup A →* ClassGroup A).range := by
  ext M
  change elevenKummerHom M = 1 ↔ ∃ N : ClassGroup A, N^2 = M
  rw [elevenKummerHom_eq_one_iff_isSquare]
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨N, pow_two N⟩
  · rintro ⟨N, rfl⟩
    exact ⟨N, pow_two N⟩

/-- The affine class group modulo squares identifies with the actual Kummer image. -/
noncomputable def elevenKummerQuotientEquivRange :
    ClassGroup A ⧸ (powMonoidHom 2 : ClassGroup A →* ClassGroup A).range ≃* elevenKummerHom.range :=
  (QuotientGroup.quotientMulEquivOfEq elevenKummerHom_ker.symm).trans
    (QuotientGroup.quotientKerEquivRange elevenKummerHom)

end Proofs.Beal.ElevenKummerExact
