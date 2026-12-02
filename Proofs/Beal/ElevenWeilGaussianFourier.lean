module

public import Proofs.Beal.ElevenWeilPeriodization
public import Proofs.Beal.ElevenWeilGaussianSums
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Fourier covariance of the Gaussian in lattice coordinates

We use the angular character exp(−2πi⟪x,w⟫) and native Lebesgue measure.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilGaussianFourier

open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Pulling back a function by an invertible real linear map transforms the frequency by its
inverse adjoint and multiplies the Fourier integral by the inverse absolute determinant. -/
theorem fourier_comp_equiv (A : V ≃L[ℝ] V) (f : V → ℂ) (w : V) :
    𝓕 (f ∘ A) w =
      (↑(|LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹) : ℂ) *
        𝓕 f (A.symm.toContinuousLinearMap.adjoint w) := by
  let u := A.symm.toContinuousLinearMap.adjoint w
  let g (x : V) := Complex.exp ((↑(-2 * π * ⟪x, u⟫) : ℂ) * Complex.I) * f x
  have hinner (x : V) : ⟪A x, u⟫ = ⟪x, w⟫ := by
    dsimp only [u]
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det A.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hd
  have hFourier : 𝓕 f u = ∫ x, g x := by rw [Real.fourier_eq']; rfl
  change _ = _ * 𝓕 f u
  rw [hFourier, Real.fourier_eq']
  calc
    _ = ∫ x, g (A x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [g, hinner, Function.comp_apply, smul_eq_mul]
    _ = ∫ x, g x ∂Measure.map A.toLinearEquiv.toLinearMap volume :=
      (integral_map_equiv A.toHomeomorph.toMeasurableEquiv g).symm
    _ = _ := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
      rfl

/-- Fourier transform of the native Gaussian pulled back by the real linear equivalence. -/
theorem fourier_gaussian_equiv (A : V ≃L[ℝ] V) (w : V) :
    𝓕 (fun x : V => (Real.exp (-π * ‖A x‖^2) : ℂ)) w =
      (↑(|LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹) : ℂ) *
        ↑(Real.exp (-π * ‖A.symm.toContinuousLinearMap.adjoint w‖^2)) := by
  change 𝓕 ((fun x : V => (Real.exp (-π * ‖x‖^2) : ℂ)) ∘ A) w = _
  rw [fourier_comp_equiv]
  congr 1
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  rw [fourier_gaussian_innerProductSpace (by simpa using pi_pos : 0 < (π : ℂ).re)]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self hπ, Complex.one_cpow, one_mul]
  congr 1
  field_simp

variable {ι : Type*} [Fintype ι]

/-- The coordinate character on ordinary tuples gives the Euclidean Fourier integral. -/
theorem integral_eq_fourier (f : EuclideanSpace ℝ ι → ℂ) (m : ι → ℤ) :
    (∫ x : ι → ℝ, Complex.exp (↑(-(2 * π * ∑ i, x i * (m i : ℝ))) * Complex.I) *
      f (WithLp.toLp 2 x)) =
      𝓕 f (WithLp.toLp 2 (fun i => (m i : ℝ))) := by
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  simp only [PiLp.inner_apply, Real.inner_apply, smul_eq_mul, neg_mul]

/-- The actual B99 coefficient of B100's Gaussian in lattice coordinates. -/
theorem characterIntegral_gaussian (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (m : ι → ℤ) :
    ElevenWeilPeriodization.characterIntegral (ElevenWeilGaussianSums.gaussian A) m =
      (↑(|LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹) : ℂ) *
        ↑(Real.exp (-π * ‖A.symm.toContinuousLinearMap.adjoint
          (WithLp.toLp 2 (fun i => (m i : ℝ)))‖^2)) :=
  (integral_eq_fourier (fun x => (Real.exp (-π * ‖A x‖^2) : ℂ)) m).trans
    (fourier_gaussian_equiv A _)

/-- The inverse adjoint as a linear equivalence on frequency space. -/
noncomputable def inverseAdjoint (A : V ≃L[ℝ] V) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse A.symm.toContinuousLinearMap.adjoint A.toContinuousLinearMap.adjoint
    (fun x => ext_inner_left ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_right])
    (fun x => ext_inner_left ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_right])

omit [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem inverseAdjoint_apply (A : V ≃L[ℝ] V) (x : V) :
    inverseAdjoint A x = A.symm.toContinuousLinearMap.adjoint x := rfl

open ElevenWeilGaussianSums ElevenWeilPeriodization

/-- Poisson summation for an arbitrary invertible linear image of the coordinate lattice. -/
theorem gaussian_poisson (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    (∑' m : ι → ℤ, gaussian A (intVec m)) =
      (↑(|LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹) : ℂ) *
        ∑' m : ι → ℤ, gaussian (inverseAdjoint A) (intVec m) := by
  let c : ℂ := ↑(|LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹)
  have hcoef : characterIntegral (gaussian A) = fun m => c * gaussian (inverseAdjoint A) (intVec m) :=
    funext (characterIntegral_gaussian A)
  have hs : Summable (characterIntegral (gaussian A)) := by
    rw [hcoef]
    exact (gaussian_summable (inverseAdjoint A)).mul_left c
  rw [tsum_eq_tsum_characterIntegral (gaussian A) (gaussian_locallySummable A) (gaussian_integrable A) hs,
    hcoef, tsum_mul_left]

/-- The same Poisson equation in real theta-sum notation. -/
theorem gaussian_poisson_real (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
    (∑' m : ι → ℤ, Real.exp (-π * ‖A (WithLp.toLp 2 (intVec m))‖^2)) =
      |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ *
        ∑' m : ι → ℤ, Real.exp (-π * ‖inverseAdjoint A (WithLp.toLp 2 (intVec m))‖^2) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_tsum, gaussian_apply] using gaussian_poisson A

end Proofs.Beal.ElevenWeilGaussianFourier
