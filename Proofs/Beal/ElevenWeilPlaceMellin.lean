module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.Ring

/-! # Mellin integrals of the real and complex place Gaussians -/

@[expose] public section

namespace Proofs.Beal.ElevenWeilPlaceMellin

open MeasureTheory Complex NumberField InfinitePlace
open scoped Real

/-- A positive place scale multiplies the embedded coordinate before squaring. -/
noncomputable def gaussian (c a t : ℝ) : ℂ := Real.exp (-(c * (a * t)^2))

private noncomputable def decay (t : ℝ) : ℂ := Real.exp (-t)

private theorem decay_convergent {s : ℂ} (hs : 0 < s.re) : MellinConvergent decay s := by
  simpa [MellinConvergent, decay, mul_comm] using Complex.GammaIntegral_convergent hs

private theorem mellin_decay {s : ℂ} (hs : 0 < s.re) : mellin decay s = Gamma s := by
  rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin]
  rfl

private theorem half_re_pos {s : ℂ} (hs : 0 < s.re) : 0 < (s / 2).re := by
  simpa using hs

/-- Absolute convergence for any positive Gaussian coefficient and scale. -/
theorem gaussian_convergent {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (gaussian c a) s := by
  have h := (MellinConvergent.comp_mul_left (a := c) hc).mpr (decay_convergent (half_re_pos hs))
  have h' := (MellinConvergent.comp_rpow (s := s) (a := 2) (by norm_num)).mpr h
  change MellinConvergent (fun t => decay (c * (a*t)^2)) s
  simpa only [Real.rpow_two] using (MellinConvergent.comp_mul_left ha).mpr h'

private theorem mellin_gaussian {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    mellin (gaussian c a) s = (a : ℂ)^(-s) * (c : ℂ)^(-(s/2)) * Gamma (s/2) / 2 := by
  let f : ℝ → ℂ := fun u => decay (c*u)
  have h := mellin_comp_mul_left (fun t : ℝ => f (t ^ (2:ℝ))) s ha
  rw [mellin_comp_rpow, show mellin f (s / (2 : ℝ)) =
    (c : ℂ) ^ (-(s / (2 : ℝ))) • mellin decay (s / (2 : ℝ)) from
    mellin_comp_mul_left decay _ hc] at h
  simp only [Complex.ofReal_ofNat, mellin_decay (half_re_pos hs), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Complex.real_smul, Complex.ofReal_inv, smul_eq_mul] at h
  convert h using 1
  · change mellin (fun t => f ((a * t) ^ (2 : ℕ))) s = _
    simp only [Real.rpow_two]
  · ring

/-- At a real place the positive half-line supplies one half of Deligne's real Gamma factor. -/
theorem mellin_real_place {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    mellin (gaussian Real.pi a) s = (a : ℂ) ^ (-s) * Gammaℝ s / 2 := by
  rw [mellin_gaussian Real.pi_pos ha hs, Gammaℝ_def, neg_div, mul_assoc]

/-- At a complex place the local degree doubles the Mellin exponent. The half-line
substitution and Deligne's factor of two together give the denominator four. -/
theorem mellin_complex_place {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    mellin (gaussian (2 * Real.pi) a) (2 * s) = (a : ℂ) ^ (-(2*s)) * Gammaℂ s / 4 := by
  have hz : 0 < (2*s).re := by simpa using hs
  rw [mellin_gaussian (by positivity) ha hz, Gammaℂ_def, show 2*s/2=s by ring]
  push_cast
  ring


private theorem prod_cpow {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (s : ℂ) :
    (∏ i ∈ t, (a i : ℂ)^s) = ((∏ i ∈ t, a i : ℝ) : ℂ)^s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ofReal_mul,
      mul_cpow_ofReal_nonneg (ha i) (Finset.prod_nonneg fun j _ => ha j), ih]

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The product of the normalized place integrals contains the inverse field norm to the
Mellin exponent and one Deligne Gamma factor per place. Here the scale measure at each
place is the ordinary positive-half-line Mellin measure. -/
theorem prod_place_mellin {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    (∏ w : InfinitePlace K, (2 * (w.mult : ℂ)) *
      mellin (gaussian ((w.mult : ℝ) * Real.pi) (w x)) ((w.mult : ℂ)*s)) =
    ((|Algebra.norm ℚ x| : ℝ) : ℂ)^(-s) * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  classical
  let g (w : InfinitePlace K) := if w.IsReal then Gammaℝ s else Gammaℂ s
  have local_eq (w : InfinitePlace K) :
      (2 * (w.mult : ℂ)) * mellin (gaussian ((w.mult : ℝ) * Real.pi) (w x)) ((w.mult : ℂ)*s) =
      (((w x)^w.mult : ℝ) : ℂ)^(-s) * g w := by
    have hw : 0 < w x := InfinitePlace.pos_iff.mpr hx
    by_cases h : w.IsReal
    · simp only [h.mult_eq_one, Nat.cast_one, one_mul, mul_one, pow_one, g, ite_eq_left h,
        mellin_real_place hw hs]
      ring
    · have hm := (not_isReal_iff_isComplex.mp h).mult_eq_two
      simp only [hm, Nat.cast_ofNat, g, ite_eq_right h, mellin_complex_place hw hs]
      rw [← Real.rpow_two (w x), ← cpow_mul_ofReal_nonneg hw.le]
      push_cast
      rw [mul_neg]
      ring
  have norm_prod := prod_cpow Finset.univ (fun w : InfinitePlace K => (w x)^w.mult)
    (fun w => pow_nonneg (InfinitePlace.pos_iff.mpr hx).le _) (-s)
  rw [InfinitePlace.prod_eq_abs_norm] at norm_prod
  have gamma_prod : (∏ w, g w) = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
    rw [InfinitePlace.prod_eq_prod_mul_prod]
    simp [g, fun w : {w : InfinitePlace K // w.IsReal} => w.property,
      fun w : {w : InfinitePlace K // w.IsComplex} => not_isReal_iff_isComplex.mpr w.property]
  simp_rw [local_eq]
  rw [Finset.prod_mul_distrib, norm_prod, gamma_prod, mul_assoc, Rat.cast_abs]

end Proofs.Beal.ElevenWeilPlaceMellin
