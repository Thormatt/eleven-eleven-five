module

public import Proofs.Beal.ElevenWeilThetaDecay
public import Proofs.Beal.ElevenWeilUnitParameters
public import Proofs.Beal.ElevenWeilPlaceScaling

/-! # Uniform radial decay of the nonzero theta series of a fractional ideal -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilIdealDecay

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding ElevenWeilUnitParameters ElevenWeilPlaceScaling
open Filter Asymptotics
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private def quadratic (z : logSpace K) (v : mixedSpace K) : ℝ :=
  Real.pi * ∑ w, (w.mult : ℝ) * (normalizedScale z w * normAtPlace w v)^2

private theorem quadratic_lower {z : logSpace K} {a : ℝ} (ha : 0 < a)
    (h : ∀ w, a ≤ normalizedScale z w) (v : mixedSpace K) :
    (Real.pi * a^2) * ‖v‖^2 ≤ quadratic z v := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w => normAtPlace w v)
  have hv : ‖v‖ = normAtPlace w v := (norm_eq_sup'_normAtPlace v).trans hw
  have hterm (u : InfinitePlace K) : 0 ≤ (u.mult : ℝ) * (normalizedScale z u * normAtPlace u v)^2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hm : (1 : ℝ) ≤ w.mult := by exact_mod_cast (show 1 ≤ w.mult from mult_pos)
  have hprod := mul_le_mul_of_nonneg_right (h w) (normAtPlace_nonneg w v)
  have hs := pow_le_pow_left₀ (mul_nonneg ha.le (normAtPlace_nonneg w v)) hprod 2
  rw [hv, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  exact hs.trans ((le_mul_of_one_le_left (sq_nonneg _) hm).trans
    (Finset.single_le_sum (fun u _ => hterm u) (Finset.mem_univ w)))

variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

private def latticeEquiv : I.val ≃ₗ[ℤ] idealLattice K I :=
  LinearEquiv.ofInjective ((mixedEmbedding K).toIntAlgHom.toLinearMap ∘ₗ
    ((I : Submodule (𝓞 K) K).subtype.restrictScalars ℤ))
    ((mixedEmbedding K).injective.comp Subtype.val_injective)

private def nonzeroEquiv : {x : I.val // (x : K) ≠ 0} ≃ {v : idealLattice K I // v ≠ 0} :=
  (latticeEquiv I).toEquiv.subtypeEquiv (fun x => by
    apply not_congr
    constructor
    · intro hx
      apply Subtype.ext
      change mixedEmbedding K (x : K) = 0
      rw [hx, map_zero]
    · intro hx
      apply (mixedEmbedding K).injective
      change mixedEmbedding K (x : K) = mixedEmbedding K 0
      rw [map_zero]
      exact congrArg Subtype.val hx)

private theorem gaussian_eq (r : ℝ) (z : logSpace K) (x : {x : I.val // (x : K) ≠ 0}) :
    placeGaussian (fun w => r * normalizedScale z w) (x.val : K) =
      Real.exp (-(r^2 * quadratic z ((nonzeroEquiv I x).val : mixedSpace K))) := by
  change Real.exp _ = Real.exp (-(r^2 * quadratic z (mixedEmbedding K (x.val : K))))
  unfold quadratic
  simp only [normAtPlace_apply]
  congr 1
  change -Real.pi * (∑ w, (w.mult : ℝ) * ((r * normalizedScale z w) * w (x.val : K))^2) = _
  have hsum : (∑ w, (w.mult : ℝ) * ((r * normalizedScale z w) * w (x.val : K))^2) =
      r^2 * ∑ w, (w.mult : ℝ) * (normalizedScale z w * w (x.val : K))^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hsum]
  ring

/-- The series over the nonzero elements of the actual ideal converges at every positive radius. -/
theorem summable_nonzero_theta (z : logSpace K) {r : ℝ} (hr : 0 < r) :
    Summable (fun x : {x : I.val // (x : K) ≠ 0} =>
      placeGaussian (fun w => r * normalizedScale z w) (x.val : K)) := by
  obtain ⟨a, ha, h⟩ := exists_lower_normalizedScale (isCompact_singleton (X := logSpace K) (x := z))
  let L := idealLattice K I
  let k := Module.finrank ℤ L + 1
  have H := (ElevenWeilThetaDecay.summable_theta_and_le_inverse_power L
    (fun v => quadratic z v) (mul_pos Real.pi_pos (sq_pos_of_pos ha)) hr
    (fun v => quadratic_lower ha (h z (by simp)) v) k (by dsimp [k]; omega)).1
  simp_rw [gaussian_eq]
  exact H.comp_injective (nonzeroEquiv I).injective

private theorem thetaSum_eq (r : ℝ) (z : logSpace K) :
    (∑' x : {x : I.val // (x : K) ≠ 0},
      placeGaussian (fun w => r * normalizedScale z w) (x.val : K)) =
    ∑' v : {v : idealLattice K I // v ≠ 0}, Real.exp (-(r^2 * quadratic z v.val)) := by
  simp_rw [gaussian_eq]
  exact (nonzeroEquiv I).tsum_eq (fun v : {v : idealLattice K I // v ≠ 0} =>
    Real.exp (-(r^2 * quadratic z v.val)))

/-- One constant works simultaneously for every shape in the compact set and every positive
radius. It can therefore be used before integrating over a unit fundamental domain. -/
theorem nonzero_theta_uniform_bound {S : Set (logSpace K)} (hS : IsCompact S)
    (k : ℕ) (hk : Module.finrank ℤ (idealLattice K I) < 2*k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ r : ℝ, 0 < r →
      (∑' x : {x : I.val // (x : K) ≠ 0},
        placeGaussian (fun w => r * normalizedScale z w) (x.val : K)) ≤ C * r⁻¹^(2*k) := by
  obtain ⟨a, ha, h⟩ := exists_lower_normalizedScale hS
  let M := ∑' v : {v : idealLattice K I // v ≠ 0}, ‖v.val‖⁻¹ ^ (2*k)
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  refine ⟨(k.factorial : ℝ) / (Real.pi * a^2)^k * M, by positivity, ?_⟩
  intro z hz r hr
  rw [thetaSum_eq]
  exact (ElevenWeilThetaDecay.summable_theta_and_le_inverse_power (idealLattice K I)
    (fun v => quadratic z v) (mul_pos Real.pi_pos (sq_pos_of_pos ha)) hr
    (fun v => quadratic_lower ha (h z hz) v) k hk).2.trans_eq (by dsimp [M]; ring)

/-- Shapes in a compact part of the unit log space give decay of every real order.
The shape can vary arbitrarily with the radial parameter. -/
theorem nonzero_theta_isBigO_rpow {S : Set (logSpace K)} (hS : IsCompact S)
    (z : ℝ → logSpace K) (hz : ∀ r ≥ 1, z r ∈ S) (b : ℝ) :
    (fun r : ℝ => ∑' x : {x : I.val // (x : K) ≠ 0},
      placeGaussian (fun w => r * normalizedScale (z r) w) (x.val : K))
      =O[atTop] (fun r : ℝ => r ^ b) := by
  obtain ⟨a, ha, h⟩ := exists_lower_normalizedScale hS
  have H := ElevenWeilThetaDecay.theta_isBigO_rpow (idealLattice K I)
    (fun r v => quadratic (z r) v) (mul_pos Real.pi_pos (sq_pos_of_pos ha))
    (fun r hr v => quadratic_lower ha (h _ (hz r hr)) v) b
  simp_rw [thetaSum_eq]
  exact H

end Proofs.Beal.ElevenWeilIdealDecay
