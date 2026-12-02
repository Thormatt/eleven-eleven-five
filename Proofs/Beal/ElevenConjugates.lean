module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conjugate quadratic factors in the (11,11,5) descent

If `t = ζ + ζ⁻¹` for a primitive eleventh root, the five factors below
come from the pairs of exponents `±1,…,±5` modulo 11.
-/

@[expose] public section

namespace Proofs.Beal

/-- The quintic polynomial for the real eleventh cyclotomic trace. -/
def elevenTracePolynomial {R : Type*} [CommRing R] (t : R) : R :=
  t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1

/-- The five conjugate factors of `x + t*y` in the real cyclotomic quintic. -/
def elevenTraceProduct {R : Type*} [CommRing R] (t x y : R) : R :=
  (x + t*y) *
  (x + (t^2 - 2)*y) *
  (x + (t^3 - 3*t)*y) *
  (x + (t^4 - 4*t^2 + 2)*y) *
  (x + (t^5 - 5*t^3 + 5*t)*y)

/-- Pairing the powers of a primitive eleventh root gives the trace polynomial. -/
theorem elevenTracePolynomial_eq_zero {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 11) : elevenTracePolynomial (ζ + ζ⁻¹) = 0 := by
  have hn : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hid : (ζ - 1) * ζ^5 * elevenTracePolynomial (ζ + ζ⁻¹) = ζ^11 - 1 := by
    unfold elevenTracePolynomial
    field_simp
    ring
  rw [hζ.pow_eq_one, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_left (mul_ne_zero (sub_ne_zero.mpr (hζ.ne_one (by decide))) (pow_ne_zero _ hn))

/-- Each factor corresponds to one inverse pair of powers of the root of unity. -/
theorem elevenTraceProduct_eq_root_pairs {K : Type*} [Field K] {ζ : K} (hn : ζ ≠ 0)
    (x y : K) : elevenTraceProduct (ζ + ζ⁻¹) x y =
      ∏ k ∈ Finset.range 5, (x + (ζ^(k+1) + (ζ⁻¹)^(k+1))*y) := by
  have h₂ : (ζ + ζ⁻¹)^2 - 2 = ζ^2 + (ζ⁻¹)^2 := by field_simp; ring
  have h₃ : (ζ + ζ⁻¹)^3 - 3*(ζ + ζ⁻¹) = ζ^3 + (ζ⁻¹)^3 := by field_simp; ring
  have h₄ : (ζ + ζ⁻¹)^4 - 4*(ζ + ζ⁻¹)^2 + 2 = ζ^4 + (ζ⁻¹)^4 := by field_simp; ring
  have h₅ : (ζ + ζ⁻¹)^5 - 5*(ζ + ζ⁻¹)^3 + 5*(ζ + ζ⁻¹) = ζ^5 + (ζ⁻¹)^5 := by
    field_simp
    ring
  simp only [elevenTraceProduct, h₂, h₃, h₄, h₅, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, Nat.reduceAdd, pow_one]

/-- The homogeneous norm form for `x + t*y`. -/
theorem elevenTraceProduct_eq {R : Type*} [CommRing R] {t : R}
    (ht : elevenTracePolynomial t = 0) (x y : R) :
    elevenTraceProduct t x y = x^5 - x^4*y - 4*x^3*y^2 + 3*x^2*y^3 + 3*x*y^4 - y^5 := by
  unfold elevenTracePolynomial at ht
  unfold elevenTraceProduct
  grobner

/-- Splitting the eleventh-power sum into its rational and five quadratic factors. -/
theorem eleven_sum_eq_conjugate_product {R : Type*} [CommRing R] {t : R}
    (ht : elevenTracePolynomial t = 0) (a b : R) :
    a^11 + b^11 = (a+b) * elevenTraceProduct t (a^2+b^2) (a*b) := by
  rw [elevenTraceProduct_eq ht]
  ring

end Proofs.Beal
