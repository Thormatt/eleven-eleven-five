module

public import Proofs.Beal.ElevenWeilIdealTheta
public import Proofs.Beal.ElevenWeilPlaceMellin

/-! # Ideal theta inversion in positive place coordinates

A complex place contributes two real coordinates, each scaled by the square root of
two times the place parameter. This cancels the complex factor in the native lattice
covolume and sends the trace-dual frequencies to reciprocal place parameters.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilPlaceScaling

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open ElevenWeilIdealDual ElevenWeilIdealTheta ElevenWeilGaussianFourier
open scoped Classical Real RealInnerProductSpace ComplexConjugate nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- The product of positive place scales counted with their local real dimensions. -/
noncomputable def placeVolume (t : InfinitePlace K → ℝ) : ℝ := ∏ w, t w ^ w.mult

/-- The ideal theta summand in the positive coordinates used by the place Mellin integrals. -/
noncomputable def placeGaussian (t : InfinitePlace K → ℝ) (x : K) : ℝ :=
  Real.exp (-Real.pi * ∑ w, (w.mult : ℝ) * (t w * w x)^2)

/-- Factor the real theta summand into exactly the place Gaussians used for Mellin integration. -/
theorem placeGaussian_eq_prod (t : InfinitePlace K → ℝ) (x : K) :
    (placeGaussian t x : ℂ) = ∏ w, ElevenWeilPlaceMellin.gaussian
      ((w.mult : ℝ) * Real.pi) (w x) (t w) := by
  unfold placeGaussian ElevenWeilPlaceMellin.gaussian
  rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro w _
  congr 2
  ring

private abbrev RPlace (K : Type*) [Field K] := {w : InfinitePlace K // IsReal w}
private abbrev CPlace (K : Type*) [Field K] := {w : InfinitePlace K // IsComplex w}
private abbrev E (K : Type*) [Field K] := euclidean.mixedSpace K

private theorem sqrtTwo_pos : (0:ℝ) < √2 := by positivity
private theorem sqrtTwo_sq : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)

/-- The real linear change of variables, using the same scale on both components of
each complex coordinate. -/
noncomputable def placeScaling (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) :
    euclidean.mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  let realPart := LinearEquiv.piCongrRight fun w : {v : InfinitePlace K // IsReal v} =>
    LinearEquiv.smulOfNeZero ℝ ℝ (t w) (ht w).ne'
  let complexPart := LinearEquiv.piCongrRight fun w : {v : InfinitePlace K // IsComplex v} =>
    LinearEquiv.smulOfNeZero ℝ ℂ (√2 * t w) (mul_pos (by positivity : (0:ℝ) < √2) (ht w)).ne'
  (euclidean.toMixed K).trans <|
    (realPart.prodCongr complexPart).toContinuousLinearEquiv.trans (euclidean.toMixed K).symm

private theorem scaling_det_product (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) :
    LinearMap.det (placeScaling t ht).toLinearEquiv.toLinearMap =
      (∏ w : RPlace K, t w) * (∏ w : CPlace K, (√2 * t w)^2) := by
  let realMap (w : RPlace K) := Algebra.lsmul ℝ ℝ ℝ (t w)
  let complexMap (w : CPlace K) := Algebra.lsmul ℝ ℝ ℂ (√2 * t w)
  let both := LinearMap.prodMap
    (LinearMap.pi fun w => (realMap w).comp (LinearMap.proj w))
    (LinearMap.pi fun w => (complexMap w).comp (LinearMap.proj w))
  change LinearMap.det (((euclidean.toMixed K).symm.toLinearEquiv : _ →ₗ[ℝ] _) ∘ₗ both ∘ₗ
    (euclidean.toMixed K).toLinearEquiv.toLinearMap) = _
  calc
    _ = LinearMap.det both := LinearMap.det_conj both (euclidean.toMixed K).symm.toLinearEquiv
    _ = _ := by
      dsimp only [both]
      rw [LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
      simp [realMap, complexMap, Algebra.det_lsmul, mul_pow]

/-- The complex-coordinate determinant contributes one extra factor of two per place. -/
theorem placeScaling_det (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) :
    LinearMap.det (placeScaling t ht).toLinearEquiv.toLinearMap =
      2^(nrComplexPlaces K) * placeVolume t := by
  rw [scaling_det_product, placeVolume, InfinitePlace.prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, pow_one, mul_pow, sqrtTwo_sq,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

private theorem norm_sq_scaling_primal (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) (x : K) :
    ‖placeScaling t ht (embed K x)‖^2 = ∑ w, (w.mult : ℝ) * (t w * w x)^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    InfinitePlace.sum_eq_sum_add_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro w _
    change ‖t w • embedding_of_isReal w.prop x‖^2 = _
    rw [_root_.norm_smul, Real.norm_of_nonneg (ht w).le, norm_embedding_of_isReal, mult_isReal]
    norm_num
  · apply Finset.sum_congr rfl
    intro w _
    change ‖(√2 * t w) • (w.val.embedding x)‖^2 = _
    rw [_root_.norm_smul, Real.norm_of_nonneg (mul_pos sqrtTwo_pos (ht w)).le,
      norm_embedding_eq, mult_isComplex, Nat.cast_ofNat]
    rw [mul_assoc, mul_pow, sqrtTwo_sq]

private theorem inverseAdjoint_eq_symm (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) (v : E K) :
    inverseAdjoint (placeScaling t ht) v = (placeScaling t ht).symm v := by
  apply ext_inner_left ℝ
  intro u
  rw [inverseAdjoint_apply, ContinuousLinearMap.adjoint_inner_right]
  simp only [WithLp.prod_inner_apply, PiLp.inner_apply]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro w _
  · change inner ℝ ((t w)⁻¹ • u.fst w) (v.fst w) = inner ℝ (u.fst w) ((t w)⁻¹ • v.fst w)
    rw [real_inner_smul_left, real_inner_smul_right]
  · change inner ℝ ((√2 * t w)⁻¹ • u.snd w) (v.snd w) = inner ℝ (u.snd w) ((√2 * t w)⁻¹ • v.snd w)
    rw [real_inner_smul_left, real_inner_smul_right]

private theorem norm_sq_scaling_dual (t : InfinitePlace K → ℝ) (ht : ∀ w, 0 < t w) (x : K) :
    ‖inverseAdjoint (placeScaling t ht) (frequency K x)‖^2 =
      ∑ w, (w.mult : ℝ) * ((t w)⁻¹ * w x)^2 := by
  rw [inverseAdjoint_eq_symm, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, InfinitePlace.sum_eq_sum_add_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro w _
    change ‖(t w)⁻¹ • embedding_of_isReal w.prop x‖^2 = _
    rw [_root_.norm_smul, Real.norm_of_nonneg (inv_pos.mpr (ht w)).le, norm_embedding_of_isReal, mult_isReal]
    norm_num
  · apply Finset.sum_congr rfl
    intro w _
    change ‖(√2 * t w)⁻¹ • (2 * conj (w.val.embedding x))‖^2 = _
    rw [_root_.norm_smul, Real.norm_of_nonneg (inv_pos.mpr (mul_pos sqrtTwo_pos (ht w))).le,
      _root_.norm_mul, Complex.norm_conj, norm_embedding_eq, mult_isComplex, Nat.cast_ofNat]
    norm_num only [Complex.norm_ofNat]
    field_simp [sqrtTwo_pos.ne', (ht w).ne']
    nlinarith [sqrtTwo_sq]

/-- The theta inversion formula for a fractional ideal in positive place coordinates.
The scalar contains the norm of the ideal and the square root of the absolute discriminant. -/
theorem theta_inversion (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ)
    (ht : ∀ w, 0 < t w) :
    (∑' x : I.val, placeGaussian t (x : K)) =
      (placeVolume t * (FractionalIdeal.absNorm I.val : ℝ) * Real.sqrt |(discr K : ℝ)|)⁻¹ *
        ∑' y : FractionalIdeal.dual ℤ ℚ I.val, placeGaussian (fun w => (t w)⁻¹) (y : K) := by
  have h := ideal_theta_inversion K I (placeScaling t ht)
  simp_rw [norm_sq_scaling_primal, norm_sq_scaling_dual] at h
  have hv : 0 < placeVolume t := Finset.prod_pos fun w _ => pow_pos (ht w) _
  have hdet : 0 < (2 : ℝ)^(nrComplexPlaces K) * placeVolume t := mul_pos (by positivity) hv
  rw [placeScaling_det, abs_of_pos hdet, mixedEmbedding.covolume_idealLattice] at h
  have htwo : (2:ℝ)^(nrComplexPlaces K) * (2⁻¹ : ℝ)^(nrComplexPlaces K) = 1 := by
    rw [← mul_pow]; norm_num
  have hfactor : (2:ℝ)^(nrComplexPlaces K) * placeVolume t *
      ((FractionalIdeal.absNorm I.val : ℝ) * (2⁻¹ : ℝ)^(nrComplexPlaces K) * Real.sqrt |(discr K : ℝ)|) =
      placeVolume t * (FractionalIdeal.absNorm I.val : ℝ) * Real.sqrt |(discr K : ℝ)| := by
    linear_combination (placeVolume t * (FractionalIdeal.absNorm I.val : ℝ) *
      Real.sqrt |(discr K : ℝ)|) * htwo
  rw [hfactor] at h
  exact h

/-- The reciprocal theta sum indexed by the inverse different times the inverse input ideal. -/
theorem theta_inversion_different (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ)
    (ht : ∀ w, 0 < t w) :
    (∑' x : I.val, placeGaussian t (x : K)) =
      (placeVolume t * (FractionalIdeal.absNorm I.val : ℝ) * Real.sqrt |(discr K : ℝ)|)⁻¹ *
        ∑' y : ((differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * I.val⁻¹),
          placeGaussian (fun w => (t w)⁻¹) (y : K) := by
  rw [← dual_eq_inv_different_mul_inv K I]
  exact theta_inversion I t ht

end Proofs.Beal.ElevenWeilPlaceScaling
