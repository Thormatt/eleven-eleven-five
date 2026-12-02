module

public import Proofs.Beal.ElevenWeilPlaceScaling
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The Mellin integral over all positive place scales -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilOrthantMellin

open MeasureTheory Complex Set NumberField NumberField.InfinitePlace
open ElevenWeilPlaceMellin ElevenWeilPlaceScaling
open scoped Classical Real

variable {K : Type*} [Field K] [NumberField K]

/-- The full strictly positive orthant in the place parameters. -/
def orthant (K : Type*) [Field K] : Set (InfinitePlace K → ℝ) :=
  Set.univ.pi fun _ => Set.Ioi 0

/-- The complex integrand with respect to ordinary product Lebesgue measure. -/
def mellinIntegrand (x : K) (s : ℂ) (t : InfinitePlace K → ℝ) : ℂ :=
  (∏ w, (t w : ℂ)^((w.mult : ℂ)*s - 1)) * (placeGaussian t x : ℂ)

/-- The Mellin integral for a single nonzero field element. The real and complex places
contribute factors of one half and one quarter, respectively. -/
def mellinValue (x : K) (s : ℂ) : ℂ :=
  ((|Algebra.norm ℚ x| : ℝ) : ℂ)^(-s) * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K /
    (2^(nrRealPlaces K) * 4^(nrComplexPlaces K))

private def localIntegrand (x : K) (s : ℂ) (w : InfinitePlace K) (u : ℝ) : ℂ :=
  (u : ℂ)^((w.mult : ℂ)*s - 1) * gaussian ((w.mult : ℝ) * Real.pi) (w x) u

private theorem factor_integrand (x : K) (s : ℂ) (t : InfinitePlace K → ℝ) :
    mellinIntegrand x s t = ∏ w, localIntegrand x s w (t w) := by
  rw [mellinIntegrand, placeGaussian_eq_prod, ← Finset.prod_mul_distrib]
  rfl

private theorem restrict_orthant :
    (volume : Measure (InfinitePlace K → ℝ)).restrict (orthant K) =
      Measure.pi (fun _ : InfinitePlace K => (volume : Measure ℝ).restrict (Ioi 0)) := by
  rw [volume_pi, orthant, Measure.restrict_pi_pi]

/-- Absolute convergence on the full product space holds as soon as the real part is positive. -/
theorem integrableOn_mellinIntegrand {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (mellinIntegrand x s) (orthant K) := by
  unfold IntegrableOn
  rw [restrict_orthant]
  rw [show mellinIntegrand x s = (fun t => ∏ w, localIntegrand x s w (t w)) from
    funext (factor_integrand x s)]
  apply Integrable.fintype_prod
  intro w
  have hm : 0 < (w.mult : ℝ) := by exact_mod_cast (mult_pos (w := w))
  have hre : 0 < ((w.mult : ℂ)*s).re := by simpa using mul_pos hm hs
  exact gaussian_convergent (mul_pos hm Real.pi_pos) (InfinitePlace.pos_iff.mpr hx) hre

private theorem factors (K : Type*) [Field K] [NumberField K] :
    (∏ w : InfinitePlace K, (2 * (w.mult : ℂ))) = 2^(nrRealPlaces K) * 4^(nrComplexPlaces K) := by
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  norm_num [mult_isReal, mult_isComplex, nrComplexPlaces]

/-- The single ordinary product-space integral equals the archimedean Gamma and norm expression. -/
theorem integral_mellinIntegrand {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in orthant K, mellinIntegrand x s t = mellinValue x s := by
  rw [restrict_orthant]
  simp_rw [factor_integrand]
  rw [integral_fintype_prod_eq_prod]
  change (∏ w : InfinitePlace K, mellin (gaussian ((w.mult : ℝ) * Real.pi) (w x)) ((w.mult : ℂ)*s)) = _
  apply (eq_div_iff (by norm_num : (2:ℂ)^nrRealPlaces K * 4^nrComplexPlaces K ≠ 0)).mpr
  rw [mul_comm, ← factors K, ← Finset.prod_mul_distrib]
  exact prod_place_mellin hx hs

private theorem prod_cpow_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (s : ℂ) :
    (∏ i ∈ S, (f i : ℂ)^s) = ((∏ i ∈ S, f i : ℝ) : ℂ)^s := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ofReal_mul,
      mul_cpow_ofReal_nonneg (hf i) (Finset.prod_nonneg fun j _ => hf j), ih]

/-- On the positive orthant the same integrand is the inverse product density for dt/t,
times the norm of the place scales to the Mellin exponent and the actual Gaussian. -/
theorem mellinIntegrand_eq_haar (x : K) (s : ℂ) {t : InfinitePlace K → ℝ}
    (ht : t ∈ orthant K) :
    mellinIntegrand x s t = ((∏ w, t w)⁻¹ : ℝ) • ((placeVolume t : ℂ)^s * placeGaussian t x) := by
  have hpos : ∀ w, 0 < t w := Set.mem_univ_pi.mp ht
  have hp (w : InfinitePlace K) : (t w : ℂ)^((w.mult : ℂ)*s) =
      (((t w)^w.mult : ℝ) : ℂ)^s := by
    simpa using cpow_mul_ofReal_nonneg (hpos w).le (w.mult : ℝ) s
  have hs (w : InfinitePlace K) : (t w : ℂ)^((w.mult : ℂ)*s - 1) =
      (t w : ℂ)⁻¹ * (((t w)^w.mult : ℝ) : ℂ)^s := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr (hpos w).ne'), cpow_one, hp, div_eq_inv_mul]
  unfold mellinIntegrand
  simp_rw [hs]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    prod_cpow_nonneg Finset.univ (fun w : InfinitePlace K => (t w)^w.mult)
      (fun w => pow_nonneg (hpos w).le _) s,
    Complex.real_smul, ofReal_inv, placeVolume, mul_assoc]
  simp only [ofReal_prod]

private theorem measurable_orthant : MeasurableSet (orthant K) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- Absolute integrability for the multiplicative-measure formulation used in the place Jacobian. -/
theorem integrableOn_haar {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => ((∏ w, t w)⁻¹ : ℝ) • ((placeVolume t : ℂ)^s * placeGaussian t x))
      (orthant K) := by
  apply (integrableOn_mellinIntegrand hx hs).congr
  exact (ae_restrict_iff' measurable_orthant).mpr (Filter.Eventually.of_forall
    fun t ht => mellinIntegrand_eq_haar x s ht)

/-- The multiplicative place integral, with the same exact finite normalization. -/
theorem integral_haar {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in orthant K, ((∏ w, t w)⁻¹ : ℝ) • ((placeVolume t : ℂ)^s * placeGaussian t x)) =
      mellinValue x s := by
  rw [← integral_mellinIntegrand hx hs]
  exact setIntegral_congr_fun measurable_orthant fun t ht => (mellinIntegrand_eq_haar x s ht).symm

end Proofs.Beal.ElevenWeilOrthantMellin
