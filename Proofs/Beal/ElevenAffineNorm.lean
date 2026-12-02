module

public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

/-! # The affine norm on the monic quintic curve

In `k[x,y]/(y² − (x⁵−c))`, the two terms of the norm of `a + by` have different
parities of degree whenever both are nonzero. This yields a domain over any field,
and rules out a regular function whose norm has degree one.
-/

@[expose] public section

namespace Proofs.Beal.ElevenAffineNorm

open Polynomial

variable {k : Type*} [Field k] {c : k}

/-- The affine coordinate ring of the monic quintic `y² = x⁵−c`. -/
abbrev CoordinateRing (c : k) := QuadraticAlgebra k[X] (X ^ 5 - C c) 0

/-- Conjugating `y` to `-y` gives the norm of `a + by`. -/
theorem norm_formula (z : CoordinateRing c) :
    z.norm = z.re ^ 2 - (X ^ 5 - C c) * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- This is also the determinant norm of the finite free `k[X]`-algebra. -/
theorem algebraNorm_formula (z : CoordinateRing c) :
    Algebra.norm k[X] z = z.re ^ 2 - (X ^ 5 - C c) * z.im ^ 2 :=
  (Algebra.norm_quadraticAlgebra_apply z).trans (norm_formula z)

theorem natDegree_norm_of_im_eq_zero (z : CoordinateRing c) (hi : z.im = 0) :
    z.norm.natDegree = 2 * z.re.natDegree := by simp [norm_formula, hi, natDegree_pow]

theorem natDegree_norm_of_im_ne_zero (z : CoordinateRing c) (hi : z.im ≠ 0) :
    z.norm.natDegree = max (2 * z.re.natDegree) (5 + 2 * z.im.natDegree) := by
  have hF : (X ^ 5 - C c : k[X]) ≠ 0 := by
    intro h
    have hdeg := natDegree_X_pow_sub_C (n := 5) c
    rw [h, natDegree_zero] at hdeg
    contradiction
  have hI : ((X ^ 5 - C c) * z.im ^ 2).natDegree = 5 + 2 * z.im.natDegree := by
    rw [natDegree_mul hF (pow_ne_zero _ hi), natDegree_X_pow_sub_C, natDegree_pow]
  have hR : (z.re ^ 2).natDegree = 2 * z.re.natDegree := natDegree_pow ..
  rw [norm_formula]
  rcases lt_or_gt_of_ne (show (z.re ^ 2).natDegree ≠ ((X ^ 5 - C c) * z.im ^ 2).natDegree by omega) with h | h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h, hI, max_eq_right (by omega)]
  · rw [natDegree_sub_eq_left_of_natDegree_lt h, hR, max_eq_left (by omega)]

/-- A quadratic element vanishes precisely when its norm vanishes. -/
@[simp] theorem norm_eq_zero_iff (z : CoordinateRing c) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro hz
    by_cases hi : z.im = 0
    · have hr : z.re = 0 := by simpa [norm_formula, hi] using hz
      exact QuadraticAlgebra.ext hr hi
    · have hd := natDegree_norm_of_im_ne_zero z hi
      rw [hz, natDegree_zero] at hd
      omega
  · rintro rfl
    exact QuadraticAlgebra.norm_zero

/-- The coordinate ring is a domain, including at `c=0`. -/
instance coordinateRing_isDomain (c : k) : IsDomain (CoordinateRing c) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨fun {z w} h => ?_⟩, inferInstance⟩
  have he : z.norm * w.norm = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
  exact (mul_eq_zero.mp he).imp (norm_eq_zero_iff z).mp (norm_eq_zero_iff w).mp

/-- No affine function on this quintic has norm of degree one. -/
theorem natDegree_norm_ne_one (z : CoordinateRing c) : z.norm.natDegree ≠ 1 := by
  by_cases hi : z.im = 0
  · rw [natDegree_norm_of_im_eq_zero z hi]
    omega
  · rw [natDegree_norm_of_im_ne_zero z hi]
    omega

/-- An affine function whose norm has degree at most one is constant. -/
theorem eq_constant_of_natDegree_norm_le_one (z : CoordinateRing c) (hd : z.norm.natDegree ≤ 1) :
    ∃ t : k, z = algebraMap k[X] (CoordinateRing c) (C t) := by
  by_cases hi : z.im = 0
  · rw [natDegree_norm_of_im_eq_zero z hi] at hd
    refine ⟨z.re.coeff 0, QuadraticAlgebra.ext ?_ ?_⟩
    · exact eq_C_of_natDegree_eq_zero (by omega)
    · exact hi
  · rw [natDegree_norm_of_im_ne_zero z hi] at hd
    omega

end Proofs.Beal.ElevenAffineNorm
