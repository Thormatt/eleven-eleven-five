module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform decay of the nonzero terms of a lattice Gaussian -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilThetaDecay

open Filter Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Retaining the kth exponential-series term bounds a Gaussian by an inverse power,
with the same constant for all scales and all nonzero lattice vectors. -/
private theorem gaussian_term_le {a t r q : ℝ} (ha : 0 < a) (ht : 0 < t) (hr : 0 < r)
    (hq : a * r ^ 2 ≤ q) (k : ℕ) :
    Real.exp (-(t ^ 2 * q)) ≤
      ((k.factorial : ℝ) / a ^ k * t⁻¹ ^ (2*k)) * r⁻¹ ^ (2*k) := by
  have hy : 0 < t ^ 2 * (a * r ^ 2) := by positivity
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  calc
    _ ≤ Real.exp (-(t ^ 2 * (a * r ^ 2))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
    _ ≤ (((t ^ 2 * (a * r ^ 2)) ^ k) / (k.factorial : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (div_pos (pow_pos hy _) hfac)).2
        (Real.pow_div_factorial_le_exp _ hy.le k)
    _ = _ := by
      rw [inv_div]
      simp only [mul_pow, pow_mul, inv_pow, div_eq_mul_inv, mul_inv_rev]
      ring

/-- A power-majorant for all nonzero terms, valid for every strictly positive scale.
The form q may depend on the vector and need only dominate a fixed squared norm. -/
theorem summable_theta_and_le_inverse_power (q : L → ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hq : ∀ x : L, a * ‖x‖ ^ 2 ≤ q x) (k : ℕ) (hk : Module.finrank ℤ L < 2*k) :
    Summable (fun x : {x : L // x ≠ 0} => Real.exp (-(t ^ 2 * q x.1))) ∧
    (∑' x : {x : L // x ≠ 0}, Real.exp (-(t ^ 2 * q x.1))) ≤
      ((k.factorial : ℝ) / a ^ k * t⁻¹ ^ (2*k)) *
        ∑' x : {x : L // x ≠ 0}, ‖x.1‖⁻¹ ^ (2*k) := by
  let s : ℝ := (k.factorial : ℝ) / a ^ k * t⁻¹ ^ (2*k)
  have hmajor := ((ZLattice.summable_norm_pow_inv L _ hk).comp_injective
    (Subtype.val_injective (p := fun x : L => x ≠ 0))).mul_left s
  have hb (x : {x : L // x ≠ 0}) :
      Real.exp (-(t ^ 2 * q x.1)) ≤ s * ‖x.1‖⁻¹ ^ (2*k) :=
    gaussian_term_le ha ht (norm_pos_iff.mpr x.property) (hq x.1) k
  have hs := hmajor.of_nonneg_of_le (fun x => (Real.exp_pos _).le) hb
  exact ⟨hs, (hs.tsum_le_tsum hb hmajor).trans_eq tsum_mul_left⟩

/-- Uniform rapid decay at infinity even when the positive quadratic weights vary
with the radial parameter. The lower bound on that family is independent of t. -/
theorem theta_isBigO_rpow (q : ℝ → L → ℝ) {a : ℝ} (ha : 0 < a)
    (hq : ∀ t ≥ 1, ∀ x : L, a * ‖x‖ ^ 2 ≤ q t x) (r : ℝ) :
    (fun t : ℝ => ∑' x : {x : L // x ≠ 0}, Real.exp (-(t ^ 2 * q t x.1)))
      =O[atTop] (fun t : ℝ => t ^ r) := by
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (-r)
  let k := max m (Module.finrank ℤ L + 1)
  have hk : Module.finrank ℤ L < 2*k := by dsimp [k]; omega
  have hr : -((2*k : ℕ) : ℝ) ≤ r := by
    have hmk : m ≤ 2*k := by dsimp [k]; omega
    have hcast : (m : ℝ) ≤ (2*k : ℕ) := by exact_mod_cast hmk
    linarith
  let M := ∑' x : {x : L // x ≠ 0}, ‖x.1‖⁻¹ ^ (2*k)
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  have hc : 0 ≤ (k.factorial : ℝ) / a ^ k := by positivity
  refine IsBigO.of_bound ((k.factorial : ℝ) / a ^ k * M) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hpos : 0 < t := zero_lt_one.trans_le ht
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hpow : t⁻¹ ^ (2*k) ≤ t ^ r := by
    calc
      _ = t ^ (-((2*k : ℕ) : ℝ)) := by rw [Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht hr
  calc
    _ ≤ ((k.factorial : ℝ) / a ^ k * t⁻¹ ^ (2*k)) * M :=
      (summable_theta_and_le_inverse_power L (q t) ha hpos (hq t ht) k hk).2
    _ = ((k.factorial : ℝ) / a ^ k * M) * t⁻¹ ^ (2*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc hM)

end Proofs.Beal.ElevenWeilThetaDecay
