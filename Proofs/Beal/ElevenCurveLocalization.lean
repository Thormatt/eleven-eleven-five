module

public import Proofs.Beal.ElevenKummerExact
public import Proofs.Beal.ElevenPointEmbedding
public import Proofs.Beal.ElevenDyadicCompletion
public import Proofs.Beal.ElevenLocalBranch
public import Mathlib.RingTheory.ClassGroup.ExtendedHom

/-! # Change of coefficient field on the curve and the descent map -/

@[expose] public section

namespace Proofs.Beal.ElevenCurveLocalization

open Polynomial ElevenAffineRing ElevenKummerHom ElevenMumfordKummer ElevenReducedHalving
  ElevenHalvingIdeals ElevenSelmerUnits
open scoped nonZeroDivisors

variable {k l : Type*} [Field k] [Field l] (i : k →+* l) (c : k)

@[simp] theorem map_branch : (branchPolynomial c).map i = branchPolynomial (i c) := by
  simp [branchPolynomial]

/-- Extend the coefficients of both components of a function on the curve. -/
noncomputable def mapCurve : CoordinateRing c →+* CoordinateRing (i c) where
  toFun z := ⟨z.re.map i, z.im.map i⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact Polynomial.map_one i
    · exact Polynomial.map_zero i
  map_add' z w := by apply QuadraticAlgebra.ext <;> simp
  map_mul' z w := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.im_mul]

theorem mapCurve_injective : Function.Injective (mapCurve i c) := by
  intro z w h
  exact QuadraticAlgebra.ext
    (Polynomial.map_injective i i.injective (congrArg QuadraticAlgebra.re h))
    (Polynomial.map_injective i i.injective (congrArg QuadraticAlgebra.im h))

@[simp] theorem mapCurve_algebraMap (p : k[X]) :
    mapCurve i c (algebraMap k[X] (CoordinateRing c) p) =
      algebraMap l[X] (CoordinateRing (i c)) (p.map i) := by
  apply QuadraticAlgebra.ext <;> simp [mapCurve]

@[simp] theorem mapCurve_ordinate : mapCurve i c (ordinate c) = ordinate (i c) := by
  apply QuadraticAlgebra.ext <;> simp [mapCurve, ordinate]

theorem mapCurve_mumford (u v : k[X]) :
    (mumfordIdeal (branchPolynomial c) u v).map (mapCurve i c) =
      mumfordIdeal (branchPolynomial (i c)) (u.map i) (v.map i) := by
  simp only [mumfordIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_sub,
    mapCurve_algebraMap]
  rw [show mapCurve i c QuadraticAlgebra.omega = ordinate (i c) from mapCurve_ordinate i c]

theorem map_point_equation {x y : k} (h : y^2 = x^5-c) :
    (i y)^2 = (i x)^5 - i c := by simpa only [map_pow, map_sub] using congrArg i h

/-- The extended point ideal vanishes at the point with the embedded coordinates. -/
theorem map_pointIdeal {x y : k} (h : y^2 = x^5-c) :
    (ElevenAffinePoints.pointIdeal h).map (mapCurve i c) =
      ElevenAffinePoints.pointIdeal (map_point_equation i c h) := by
  rw [ElevenAffinePoints.pointIdeal_eq_span, ElevenAffinePoints.pointIdeal_eq_span,
    Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  simp [mapCurve]

section Classes

variable [IsDedekindDomain (CoordinateRing c)] [IsDedekindDomain (CoordinateRing (i c))]

/-- Extending ideals from the global curve to the same curve over the larger field. -/
noncomputable def mapClass : ClassGroup (CoordinateRing c) →* ClassGroup (CoordinateRing (i c)) :=
  ClassGroup.map (mapCurve i c) (mapCurve_injective i c)

theorem mapClass_mumford (u v : k[X]) (hu : u ≠ 0) :
    mapClass i c (ClassGroup.mk0 (mumfordNonzero (branchPolynomial c) u v hu)) =
      ClassGroup.mk0 (mumfordNonzero (branchPolynomial (i c)) (u.map i) (v.map i)
        ((Polynomial.map_ne_zero_iff i.injective).mpr hu)) := by
  rw [mapClass, ClassGroup.map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact mapCurve_mumford i c u v

/-- A point ideal class extends to the class of its embedded point. -/
theorem mapClass_point {x y : k} (h : y^2=x^5-c) :
    mapClass i c (ClassGroup.mk0 ⟨ElevenAffinePoints.pointIdeal h,
      mem_nonZeroDivisors_of_ne_zero (ElevenAffinePoints.pointIdeal_ne_zero h)⟩) =
    ClassGroup.mk0 ⟨ElevenAffinePoints.pointIdeal (map_point_equation i c h),
      mem_nonZeroDivisors_of_ne_zero (ElevenAffinePoints.pointIdeal_ne_zero _)⟩ := by
  rw [mapClass, ClassGroup.map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact map_pointIdeal i c h

end Classes

/-- Extend coefficients in the field obtained by adjoining the branch root. -/
noncomputable def mapBranch : AdjoinRoot (branchPolynomial c) →+* AdjoinRoot (branchPolynomial (i c)) :=
  AdjoinRoot.map i _ _ (by rw [map_branch])

theorem mapBranch_mk (p : k[X]) :
    mapBranch i c (AdjoinRoot.mk (branchPolynomial c) p) =
      AdjoinRoot.mk (branchPolynomial (i c)) (p.map i) := by
  simp [mapBranch, AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
    ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

/-- Field embeddings send square classes to square classes. -/
noncomputable def mapSquareClass (j : k →+* l) : SquareClass k →* SquareClass l :=
  QuotientGroup.map _ _ (Units.map j.toMonoidHom) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨Units.map j.toMonoidHom x, (map_pow _ x 2).symm⟩)

@[simp] theorem mapSquareClass_mk (j : k →+* l) (x : kˣ) :
    mapSquareClass j (squareClass k x) = squareClass l (Units.map j.toMonoidHom x) := rfl

/-- The signed unit of a reduced representative commutes with extension of coefficients. -/
theorem map_mumfordUnit [Fact (Irreducible (branchPolynomial c))]
    [Fact (Irreducible (branchPolynomial (i c)))] {u : k[X]} (hu : u.Monic)
    (hd : u.natDegree < 5) :
    Units.map (mapBranch i c).toMonoidHom (mumfordUnit (c := c) u hu.ne_zero) =
      mumfordUnit (c := i c) (u.map i) (hu.map i).ne_zero := by
  apply Units.ext
  change mapBranch i c (mumfordUnit (c := c) u hu.ne_zero : _) = _
  rw [mumfordUnit_val hu hd, mumfordUnit_val (hu.map i) (by simpa using hd),
    map_mul, map_pow, map_neg, map_one, mapBranch_mk]
  simp

variable (j : ElevenRealField →+* l)
local notation "c₀" => elevenCurveConstant
local notation "D" => CoordinateRing c₀
local notation "F₀" => branchPolynomial c₀

local instance : Fact (Irreducible F₀) := ⟨elevenCurve_quintic_irreducible⟩
local instance : IsDedekindDomain D :=
  ElevenAffineDedekind.quintic_isDedekindDomain c₀ ElevenAffinePoints.elevenCurveConstant_ne_zero

/-- Send the degree-25 field into the branch algebra over an extension of the base field. -/
noncomputable def restrictSelmer : ElevenSelmerField →+* AdjoinRoot (branchPolynomial (j c₀)) :=
  (mapBranch j c₀).comp elevenCurveRootEquiv.symm.toRingHom

@[simp] theorem restrictSelmer_algebraMap (a : ElevenRealField) :
    restrictSelmer j (algebraMap ElevenRealField ElevenSelmerField a) =
      algebraMap l (AdjoinRoot (branchPolynomial (j c₀))) (j a) := by
  change mapBranch j c₀ (elevenCurveRootEquiv.symm (algebraMap _ _ a)) = _
  rw [AlgEquiv.commutes]
  exact AdjoinRoot.map_of _ _ _ _ _

@[simp] theorem restrictSelmer_theta :
    restrictSelmer j elevenSelmerTheta = AdjoinRoot.root (branchPolynomial (j c₀)) := by
  have hr : elevenCurveRootEquiv (AdjoinRoot.root F₀) = elevenSelmerTheta := by
    change aeval elevenSelmerTheta (X : ElevenRealField[X]) = elevenSelmerTheta
    exact aeval_X _
  change mapBranch j c₀ (elevenCurveRootEquiv.symm elevenSelmerTheta) = _
  rw [← hr, AlgEquiv.symm_apply_apply]
  exact AdjoinRoot.map_root _ _ _ _

/-- On every ideal class, projecting globally and then extending its square class
agrees with extending the ideal and applying the local Kummer homomorphism. -/
theorem kummer_commutes [IsDedekindDomain (CoordinateRing (j c₀))]
    [Fact (Irreducible (branchPolynomial (j c₀)))] (M : ClassGroup D) :
    mapSquareClass (restrictSelmer j) (elevenKummerHom M) =
      kummerHom (j c₀) (mapClass j c₀ M) := by
  obtain ⟨u, v, hu, hd, _, hv, rfl⟩ := ElevenKummerExact.exists_reduced_representative M
  rw [ElevenKummerExact.reduced_kummer_value hu hd hv, mapSquareClass_mk, mapClass_mumford]
  have h2 : (2 : l) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using j.injective.ne (by norm_num : (2 : ElevenRealField) ≠ 0)
  have huv := isCoprime_pair (isCoprime_branch elevenCurve_quintic_irreducible hu.ne_zero
    (by rw [natDegree_X_pow_sub_C]; omega)) hv
  have hv' : u.map j ∣ branchPolynomial (j c₀) - (v.map j)^2 := by
    simpa [branchPolynomial] using Polynomial.map_dvd j hv
  have huv' : IsCoprime (u.map j) (v.map j) := huv.map (Polynomial.mapRingHom j)
  have hloc : kummerHom (j c₀) (ClassGroup.mk0 (mumfordNonzero (branchPolynomial (j c₀))
      (u.map j) (v.map j) (hu.map j).ne_zero)) =
      squareClass _ (mumfordUnit (c := j c₀) (u.map j) (hu.map j).ne_zero) := by
    refine (mumfordKummerTo (RingHom.id _) h2 (hu.map j).ne_zero huv' hv').trans ?_
    apply congrArg (squareClass _)
    exact Units.ext rfl
  rw [hloc]
  apply congrArg (squareClass _)
  trans Units.map (mapBranch j c₀).toMonoidHom (mumfordUnit (c := c₀) u hu.ne_zero)
  · apply Units.ext
    change mapBranch j c₀ (elevenCurveRootEquiv.symm (elevenCurveRootEquiv _)) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  · exact map_mumfordUnit j c₀ hu (by omega)

local notation "j₂" => ElevenDyadicCompletion.embed

local instance : IsDedekindDomain (CoordinateRing (j₂ c₀)) :=
  ElevenAffineDedekind.quintic_isDedekindDomain _ (by
    have h := ElevenDyadicCompletion.embed.injective.ne ElevenAffinePoints.elevenCurveConstant_ne_zero
    simpa only [map_zero] using h)

/-- The field obtained by adjoining the branch root over the dyadic completion of K. -/
noncomputable abbrev LocalBranchField := AdjoinRoot (branchPolynomial (j₂ c₀))

instance localBranchIrreducible : Fact (Irreducible (branchPolynomial (j₂ c₀))) :=
  ⟨ElevenLocalBranch.branch_irreducible⟩

/-- The image of the degree-25 generator used by the computational certificate. -/
noncomputable def localGenerator : LocalBranchField := restrictSelmer j₂ elevenSelmerGenerator

theorem localGenerator_pow : localGenerator^5 =
    algebraMap ElevenDyadicCompletion.LocalField LocalBranchField (j₂ (elevenRadicand realTraceElement)) := by
  simpa only [localGenerator, map_pow, restrictSelmer_algebraMap] using
    congrArg (restrictSelmer j₂) elevenSelmerGenerator_pow

theorem localGenerator_sq_mul_root :
    localGenerator^2 * AdjoinRoot.root (branchPolynomial (j₂ c₀)) =
      algebraMap ElevenDyadicCompletion.LocalField LocalBranchField (j₂ (2-realTraceElement)) := by
  have h : elevenSelmerGenerator^2 * elevenSelmerTheta =
      algebraMap ElevenRealField ElevenSelmerField (2-realTraceElement) := by
    rw [elevenSelmerTheta]
    field_simp [elevenSelmerGenerator_ne_zero]
  simpa only [localGenerator, map_mul, map_pow, restrictSelmer_theta, restrictSelmer_algebraMap]
    using congrArg (restrictSelmer j₂) h

/-- Extension of global C3 divisor classes to the actual dyadic coefficient field. -/
noncomputable def elevenLocalize : ClassGroup D →* ClassGroup (CoordinateRing (j₂ c₀)) :=
  mapClass j₂ c₀

/-- The Kummer homomorphism on the dyadic curve in its own branch field. -/
noncomputable def elevenLocalKummer :
    ClassGroup (CoordinateRing (j₂ c₀)) →* SquareClass LocalBranchField :=
  kummerHom (j₂ c₀)

/-- Localization and the dyadic Kummer homomorphism commute on the full global class group. -/
theorem dyadic_kummer_commutes (M : ClassGroup D) :
    mapSquareClass (restrictSelmer j₂) (elevenKummerHom M) =
      elevenLocalKummer (elevenLocalize M) :=
  kummer_commutes j₂ M

/-- The class of the embedded point in the local curve's affine class group. -/
noncomputable def embeddedPointClass {a b : ElevenRealField} (h : b^2 = a^5-c₀) :
    ClassGroup (CoordinateRing (j₂ c₀)) := ClassGroup.mk0
      ⟨ElevenAffinePoints.pointIdeal (map_point_equation j₂ c₀ h),
       mem_nonZeroDivisors_of_ne_zero (ElevenAffinePoints.pointIdeal_ne_zero _)⟩

theorem elevenLocalize_point {a b : ElevenRealField} (h : b^2 = a^5-c₀) :
    elevenLocalize (ElevenAffinePoints.elevenPointClass h) = embeddedPointClass h :=
  mapClass_point j₂ c₀ h

/-- In the completed curve the disk divisor is the class of the embedded disk point
divided by that of the embedded central point. -/
theorem elevenLocalize_disk (u : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1) :
    elevenLocalize (ElevenDiskKummer.diskDivisor u z h) =
      embeddedPointClass (eleven_monic_point_of_disk u z h) /
      embeddedPointClass (eleven_monic_point_of_disk 1 0 (by norm_num)) := by
  rw [ElevenDiskKummer.diskDivisor, _root_.map_div, elevenLocalize_point, elevenLocalize_point]

/-- Extending the point classes preserves and reflects equality of points on the global curve. -/
theorem embeddedPointClass_eq_iff {a b x y : ElevenRealField}
    (hp : b^2 = a^5-c₀) (hq : y^2 = x^5-c₀) :
    embeddedPointClass hp = embeddedPointClass hq ↔
      ElevenAffinePoints.elevenPointClass hp = ElevenAffinePoints.elevenPointClass hq := by
  rw [ElevenPointEmbedding.elevenPointClass_eq_iff]
  have hy {r s : ElevenDyadicCompletion.LocalField} (h : s^2 = r^5-j₂ c₀) : s ≠ 0 := by
    intro hs
    apply ElevenLocalBranch.branch_irreducible.not_isRoot_of_natDegree_ne_one (by
      rw [natDegree_X_pow_sub_C]; decide)
    simpa [IsRoot, hs] using h.symm
  constructor
  · intro h
    have p := map_point_equation j₂ c₀ hp
    have q := map_point_equation j₂ c₀ hq
    obtain ⟨ha, hb⟩ := ElevenPointEmbedding.point_coordinates_of_classes_eq p q
      ElevenLocalBranch.branch_irreducible.squarefree (by norm_num) (hy p) (hy q) h
    exact ⟨ElevenDyadicCompletion.embed.injective ha, ElevenDyadicCompletion.embed.injective hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A disk divisor can become trivial in the completed curve only at its central point. -/
theorem elevenLocalize_disk_eq_one_iff (u : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1) :
    elevenLocalize (ElevenDiskKummer.diskDivisor u z h) = 1 ↔ u = 1 ∧ z = 0 := by
  calc
    _ ↔ ElevenDiskKummer.diskDivisor u z h = 1 := by
      rw [elevenLocalize_disk, ElevenDiskKummer.diskDivisor, div_eq_one, div_eq_one,
        embeddedPointClass_eq_iff]
    _ ↔ _ := ElevenPointEmbedding.diskDivisor_eq_one_iff u z h

end Proofs.Beal.ElevenCurveLocalization
