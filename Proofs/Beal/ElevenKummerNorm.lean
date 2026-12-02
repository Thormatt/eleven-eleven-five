module

public import Proofs.Beal.ElevenKummerExact
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-! # The relative norm of the C3 Kummer value

For a monic Mumford polynomial u, the relative norm of its signed value is
Res(u,f). The pair relation makes this Res(u,v)², including when u has
repeated roots. Thus the norm on square classes kills every C3 Kummer value.
-/

@[expose] public section

namespace Proofs.Beal.ElevenKummerNorm

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

/-- The resultant of a monic polynomial is the product of evaluations over all
its roots, with multiplicity, after passage to an algebraic closure. -/
theorem algebraMap_resultant (E : Type*) [Field E] [Algebra k E] [IsAlgClosed E]
    {f : k[X]} (hf : f.Monic) (g : k[X]) :
    algebraMap k E (resultant f g) =
      ((f.aroots E).map (fun x => aeval x g)).prod := by
  let ι := algebraMap k E
  have hd : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective ι.injective f
  have hg : (g.map ι).natDegree ≤ g.natDegree := natDegree_map_le
  change ι (resultant f g f.natDegree g.natDegree) = _
  rw [← resultant_map_map, ← hd, resultant_eq_prod_eval _ _ _ hg (IsAlgClosed.splits _),
    (hf.map ι).leadingCoeff, one_pow, one_mul]
  simp only [aroots, ι, eval_map_algebraMap]

/-- The norm of polynomial evaluation in an irreducible simple extension is a resultant. -/
theorem norm_mk_eq_resultant [CharZero k] {f : k[X]} [hF : Fact (Irreducible f)]
    (hf : f.Monic) (g : k[X]) :
    Algebra.norm k (AdjoinRoot.mk f g) = resultant f g := by
  classical
  let E := AlgebraicClosure k
  let : FiniteDimensional k (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  apply (algebraMap k E).injective
  rw [Algebra.norm_eq_prod_embeddings, algebraMap_resultant E hf]
  let e := AdjoinRoot.equiv E k f hf.ne_zero
  calc
    _ = ∏ x : { x // x ∈ f.aroots E }, aeval (x : E) g := by
      apply Fintype.prod_equiv e
      intro σ
      change σ (AdjoinRoot.mk f g) = aeval (σ (AdjoinRoot.root f)) g
      rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
    _ = _ := by
      rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr]
      · exact nodup_roots (hF.out.separable.map)
      · intro x; rfl

/-- Swapping the arguments of the resultant absorbs the sign in the Mumford evaluation. -/
theorem norm_signed_mk [CharZero k] {f : k[X]} [Fact (Irreducible f)] (hf : f.Monic) (u : k[X]) :
    Algebra.norm k ((-1 : AdjoinRoot f)^u.natDegree * AdjoinRoot.mk f u) = resultant u f := by
  have hneg : Algebra.norm k (-1 : AdjoinRoot f) = (-1 : k)^f.natDegree := by
    have he : (-1 : AdjoinRoot f) = algebraMap k (AdjoinRoot f) (-1) := by simp
    rw [he, Algebra.norm_algebraMap, show Module.finrank k (AdjoinRoot f) = f.natDegree
      from finrank_quotient_span_eq_natDegree]
  rw [map_mul, map_pow, hneg, norm_mk_eq_resultant hf, ← pow_mul,
    Nat.mul_comm f.natDegree u.natDegree]
  exact (resultant_comm u f _ _).symm

/-- The Mumford congruence identifies the relative norm with an explicit square in k. -/
theorem resultant_eq_square {u f v : k[X]} (hu : u.Monic) (hv : u ∣ f-v^2) :
    resultant u f = (resultant u v)^2 := by
  let E := AlgebraicClosure k
  apply (algebraMap k E).injective
  rw [map_pow, algebraMap_resultant E hu, algebraMap_resultant E hu, ← Multiset.prod_map_pow]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have he := aeval_eq_zero_of_dvd_aeval_eq_zero hv (mem_aroots.mp hx).2
  simpa only [map_sub, map_pow, sub_eq_zero] using he

open ElevenAffineRing ElevenKummerHom ElevenSelmerUnits ElevenMumfordKummer

local notation "F" => branchPolynomial elevenCurveConstant
local notation "A" => CoordinateRing elevenCurveConstant

local instance : Fact (Irreducible F) := ⟨elevenCurve_quintic_irreducible⟩

/-- The relative field norm descends to a homomorphism between square-class groups. -/
noncomputable def squareClassNorm (K L : Type*) [Field K] [Field L] [Algebra K L] :
    SquareClass L →* SquareClass K :=
  QuotientGroup.map _ _ (Units.map (Algebra.norm K (S := L))) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨Units.map (Algebra.norm K (S := L)) x, (map_pow _ x 2).symm⟩)

@[simp] theorem squareClassNorm_mk (K L : Type*) [Field K] [Field L] [Algebra K L] (z : Lˣ) :
    squareClassNorm K L (squareClass L z) = squareClass K (Units.map (Algebra.norm K (S := L)) z) := rfl

/-- The relative norm of the actual signed representative has a specified base-field square root. -/
theorem norm_mumfordUnit {u v : ElevenRealField[X]} (hu : u.Monic)
    (hd : u.natDegree ≤ 2) (hv : u ∣ F - v^2) :
    Algebra.norm ElevenRealField (elevenCurveRootEquiv (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero :
      AdjoinRoot F)) = (resultant u v)^2 := by
  rw [Algebra.norm_eq_of_algEquiv elevenCurveRootEquiv, mumfordUnit_val hu (by omega),
    norm_signed_mk (monic_X_pow_sub_C _ (by decide)), resultant_eq_square hu hv]

/-- All Kummer values on the affine class group have trivial relative norm square class. -/
theorem squareClassNorm_elevenKummerHom (M : ClassGroup A) :
    squareClassNorm ElevenRealField ElevenSelmerField (elevenKummerHom M) = 1 := by
  obtain ⟨u, v, hu, hd, _, hv, hM⟩ := ElevenKummerExact.exists_reduced_kummer_value M
  rw [hM, squareClassNorm_mk]
  apply (QuotientGroup.eq_one_iff _).mpr
  have hs := norm_mumfordUnit hu hd hv
  have hsq : IsSquare (Algebra.norm ElevenRealField
      (elevenCurveRootEquiv (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero : AdjoinRoot F))) :=
    ⟨resultant u v, by simpa only [pow_two] using hs⟩
  let n := Units.map (Algebra.norm ElevenRealField)
    (Units.map elevenCurveRootEquiv.toRingHom.toMonoidHom
      (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero))
  have hn : IsSquare (n : ElevenRealField) := hsq
  obtain ⟨w, hw⟩ := Units.isSquare_coe_iff.mp hn
  exact ⟨w, by simpa only [powMonoidHom_apply, pow_two] using hw.symm⟩

/-- Every unit representative of an actual C3 Kummer class has square relative norm. -/
theorem isSquare_norm_of_representative (M : ClassGroup A) (z : ElevenSelmerFieldˣ)
    (hz : squareClass ElevenSelmerField z = elevenKummerHom M) :
    IsSquare (Algebra.norm ElevenRealField (z : ElevenSelmerField)) := by
  have hc := squareClassNorm_elevenKummerHom M
  rw [← hz, squareClassNorm_mk] at hc
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp hc
  refine ⟨(w : ElevenRealField), ?_⟩
  have he := congrArg (fun a : ElevenRealFieldˣ => (a : ElevenRealField)) hw
  change (w : ElevenRealField)^2 = Algebra.norm ElevenRealField (z : ElevenSelmerField) at he
  simpa only [pow_two] using he.symm

theorem elevenKummerHom_range_le_norm_ker :
    elevenKummerHom.range ≤ (squareClassNorm ElevenRealField ElevenSelmerField).ker := by
  rintro _ ⟨M, rfl⟩
  exact squareClassNorm_elevenKummerHom M

end Proofs.Beal.ElevenKummerNorm
