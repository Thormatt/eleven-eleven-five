module

public import Proofs.Beal.ElevenWeilGaussianFourier
public import Proofs.Beal.ElevenWeilIdealDual

/-! # Gaussian inversion on an embedded fractional ideal

The dual is indexed by field elements with integral trace pairing. Its vector at a
complex place is twice the conjugate embedding, in the native Euclidean measure.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilIdealTheta

open NumberField NumberField.mixedEmbedding Module MeasureTheory Real
open ElevenWeilIdealDual ElevenWeilGaussianFourier ElevenWeilPeriodization
open scoped Classical RealInnerProductSpace nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

private abbrev Index := Free.ChooseBasisIndex ℤ I.val
private abbrev E := euclidean.mixedSpace K

private noncomputable def latticeBasis : Basis (Index K I) ℝ (E K) :=
  (fractionalIdealLatticeBasis K I).map (euclidean.toMixed K).symm.toLinearEquiv

private noncomputable def frame : OrthonormalBasis (Index K I) ℝ (E K) :=
  (euclidean.stdOrthonormalBasis K).reindex <| Fintype.equivOfCardEq <|
    (finrank_eq_card_basis (euclidean.stdOrthonormalBasis K).toBasis).symm.trans
      (finrank_eq_card_basis (latticeBasis K I))

private noncomputable def basisChange : E K ≃L[ℝ] E K :=
  ((frame K I).toBasis.equiv (latticeBasis K I) (Equiv.refl _)).toContinuousLinearEquiv

set_option maxRecDepth 3000 in
private theorem basisChange_frame (i : Index K I) :
    basisChange K I (frame K I i) = embed K (basisOfFractionalIdeal K I i) := by
  change (frame K I).toBasis.equiv (latticeBasis K I) (Equiv.refl _) ((frame K I).toBasis i) = _
  simp only [Basis.equiv_apply, Equiv.refl_apply]
  change (euclidean.toMixed K).symm (fractionalIdealLatticeBasis K I i) = _
  rw [fractionalIdealLatticeBasis_apply]
  rfl

private theorem basisChange_det :
    |LinearMap.det (basisChange K I).toLinearEquiv.toLinearMap| =
      ZLattice.covolume (idealLattice K I) := by
  classical
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (fundamentalDomain_idealLattice K I)]
  have hvol : volume.real (ZSpan.fundamentalDomain (latticeBasis K I)) =
      volume.real (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I)) := by
    rw [latticeBasis, ← ZSpan.map_fundamentalDomain]
    change volume.real ((euclidean.toMixed K).symm '' _) = _
    rw [(euclidean.toMixed K).image_symm_eq_preimage]
    exact (euclidean.volumePreserving_toMixed K).measureReal_preimage
      (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet
  rw [← hvol, ZSpan.measureReal_fundamentalDomain _ volume (frame K I).toBasis]
  have hunit : volume.real (ZSpan.fundamentalDomain (frame K I).toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    change (volume (parallelepiped (frame K I))).toReal = 1
    rw [(frame K I).volume_parallelepiped, ENNReal.toReal_one]
  rw [hunit, mul_one]
  exact congrArg abs ((latticeBasis K I).det_basis (frame K I).toBasis)

private noncomputable def primalCoords : (Index K I → ℤ) ≃ I.val :=
  (fractionalIdealBasis K I.val).equivFun.symm.toEquiv

private theorem embed_primalCoords (m : Index K I → ℤ) :
    embed K (primalCoords K I m) =
      ∑ i, (m i : ℝ) • embed K (basisOfFractionalIdeal K I i) := by
  let embedAdd : K →+ E K :=
    (euclidean.toMixed K).symm.toAddEquiv.toAddMonoidHom.comp (mixedEmbedding K).toAddMonoidHom
  change embedAdd ((fractionalIdealBasis K I.val).equivFun.symm m : I.val) = _
  rw [Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Submodule.coe_smul_of_tower, map_zsmul, basisOfFractionalIdeal_apply]
  exact_mod_cast (show (m i) • embedAdd (fractionalIdealBasis K I.val i) =
    (m i) • embed K (fractionalIdealBasis K I.val i) from rfl)

private theorem dual_mem_span (y : K) :
    y ∈ FractionalIdeal.dual ℤ ℚ I.val ↔
      y ∈ Submodule.span ℤ (Set.range (basisOfFractionalIdeal K I).traceDual) := by
  let b := basisOfFractionalIdeal K I
  have h : (I.val : Submodule (𝓞 K) K).restrictScalars ℤ = Submodule.span ℤ (Set.range b) :=
    Submodule.ext fun _ => (mem_span_basisOfFractionalIdeal K).symm
  change y ∈ ((FractionalIdeal.dual ℤ ℚ I.val : Submodule (𝓞 K) K).restrictScalars ℤ) ↔ _
  rw [FractionalIdeal.coeToSubmodule_dual _ _ I.ne_zero, Submodule.traceDual_span_of_basis ℤ _ b h]

private noncomputable def dualCoords :
    (Index K I → ℤ) ≃ FractionalIdeal.dual ℤ ℚ I.val :=
  (((basisOfFractionalIdeal K I).traceDual.restrictScalars ℤ).equivFun.symm.toEquiv).trans
    (Equiv.subtypeEquivProp (funext fun y => propext (dual_mem_span K I y).symm))

private theorem inner_dualCoords (i : Index K I) (m : Index K I → ℤ) :
    ⟪embed K (basisOfFractionalIdeal K I i), frequency K (dualCoords K I m)⟫ = (m i : ℝ) := by
  let b := basisOfFractionalIdeal K I
  let z := (b.traceDual.restrictScalars ℤ).equivFun.symm m
  change ⟪embed K (b i), frequency K (z : K)⟫ = _
  rw [inner_embed_frequency, mul_comm]
  change ((Algebra.traceForm ℚ K (z : K) (b i) : ℚ) : ℝ) = _
  rw [← b.traceDual_repr_apply, ← b.traceDual.restrictScalars_repr_apply ℤ z]
  have h := congrFun ((b.traceDual.restrictScalars ℤ).equivFun.apply_symm_apply m) i
  change (b.traceDual.restrictScalars ℤ).repr z i = m i at h
  rw [h]
  norm_num

set_option maxRecDepth 3000 in
/-- Gaussian theta inversion for the actual fractional ideal and its arithmetic trace dual.
The scaling is any invertible real linear map of the mixed Euclidean space. -/
theorem ideal_theta_inversion (S : euclidean.mixedSpace K ≃L[ℝ] euclidean.mixedSpace K) :
    (∑' x : I.val, Real.exp (-π * ‖S (embed K x)‖^2)) =
      (|LinearMap.det S.toLinearEquiv.toLinearMap| * ZLattice.covolume (idealLattice K I))⁻¹ *
        ∑' y : FractionalIdeal.dual ℤ ℚ I.val,
          Real.exp (-π * ‖inverseAdjoint S (frequency K y)‖^2) := by
  classical
  let o := frame K I
  let γ := basisChange K I
  let U := o.repr.toContinuousLinearEquiv
  let A := (U.symm.trans (γ.trans S)).trans U
  let v (m : Index K I → ℤ) := WithLp.toLp 2 (intVec m)
  have hd : |LinearMap.det A.toLinearEquiv.toLinearMap| =
      |LinearMap.det S.toLinearEquiv.toLinearMap| * ZLattice.covolume (idealLattice K I) := by
    change |LinearMap.det ((U.toLinearEquiv : _ →ₗ[ℝ] _) ∘ₗ
      (S.toLinearEquiv.toLinearMap ∘ₗ γ.toLinearEquiv.toLinearMap) ∘ₗ
      U.toLinearEquiv.symm.toLinearMap)| = _
    rw [LinearMap.det_conj, LinearMap.det_comp, abs_mul, basisChange_det]
  have hpr (m) : ‖A (v m)‖ = ‖S (embed K (primalCoords K I m))‖ := by
    change ‖o.repr (S (γ (o.repr.symm (v m))))‖ = _
    rw [o.repr.norm_map, ← o.sum_repr_symm, map_sum, embed_primalCoords]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact congrArg ((m i : ℝ) • ·) (basisChange_frame K I i)
  have hdu (m) : ‖inverseAdjoint A (v m)‖ =
      ‖inverseAdjoint S (frequency K (dualCoords K I m))‖ := by
    rw [← o.repr.symm.norm_map (inverseAdjoint A (v m))]
    congr 1
    apply InnerProductSpace.ext_inner_left_basis (o.toBasis.map (γ.trans S).toLinearEquiv)
    intro i
    change ⟪S (γ (o i)), o.repr.symm (inverseAdjoint A (v m))⟫ =
      ⟪S (γ (o i)), inverseAdjoint S (frequency K (dualCoords K I m))⟫
    calc
      _ = ⟪A (o.repr (o i)), inverseAdjoint A (v m)⟫ := by
        rw [← o.repr.inner_map_map, o.repr.apply_symm_apply]
        change ⟪_, _⟫ = ⟪o.repr (S (γ (o.repr.symm (o.repr (o i))))), _⟫
        rw [o.repr.symm_apply_apply]
      _ = (m i : ℝ) := by
        rw [inverseAdjoint_apply, ContinuousLinearMap.adjoint_inner_right]
        change ⟪A.symm (A (o.repr (o i))), v m⟫ = _
        rw [A.symm_apply_apply, o.repr_self, EuclideanSpace.inner_single_left]
        simp [v, intVec]
      _ = _ := by
        rw [inverseAdjoint_apply, ContinuousLinearMap.adjoint_inner_right]
        change _ = ⟪S.symm (S (γ (o i))), frequency K (dualCoords K I m)⟫
        rw [S.symm_apply_apply, basisChange_frame, inner_dualCoords]
  let F (x : I.val) := Real.exp (-π * ‖S (embed K x)‖^2)
  let G (y : FractionalIdeal.dual ℤ ℚ I.val) := Real.exp (-π * ‖inverseAdjoint S (frequency K y)‖^2)
  calc
    _ = ∑' m, F (primalCoords K I m) := ((primalCoords K I).tsum_eq F).symm
    _ = _ * ∑' m, G (dualCoords K I m) := by
      have h := gaussian_poisson_real A
      change (∑' m, Real.exp (-π * ‖A (v m)‖^2)) = _ * ∑' m, Real.exp (-π * ‖inverseAdjoint A (v m)‖^2) at h
      simpa only [hpr, hdu, hd, F, G] using h
    _ = _ := congrArg (_ * ·) ((dualCoords K I).tsum_eq G)

/-- In the arithmetic indexing of the dual sum, the dual ideal is the inverse different times
the inverse input ideal. -/
theorem ideal_theta_inversion_different (S : euclidean.mixedSpace K ≃L[ℝ] euclidean.mixedSpace K) :
    (∑' x : I.val, Real.exp (-π * ‖S (embed K x)‖^2)) =
      (|LinearMap.det S.toLinearEquiv.toLinearMap| * ZLattice.covolume (idealLattice K I))⁻¹ *
        ∑' y : ((differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * I.val⁻¹),
          Real.exp (-π * ‖inverseAdjoint S (frequency K y)‖^2) := by
  rw [← dual_eq_inv_different_mul_inv K I]
  exact ideal_theta_inversion K I S

end Proofs.Beal.ElevenWeilIdealTheta
