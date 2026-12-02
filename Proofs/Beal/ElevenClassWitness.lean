module

public import Proofs.Beal.ElevenKummerNorm
public import Proofs.Beal.ElevenSquareCharacters
public import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime

/-! # Principal ideal witnesses in the absolute field

The B12 polynomial variable is the negative of the Lean generator. A denominator
2^j on a term of degree 5j+r is absorbed by the integral element x^5/2.
-/

@[expose] public section

namespace Proofs.Beal.ElevenClassWitness

open Polynomial Ideal NumberField ElevenKummerNorm
open scoped NumberField

local notation "L" => ElevenSelmerField
local notation "b" => elevenSelmerGenerator
local notation "F" => elevenAbsolutePolynomial

theorem absolute_monic : Monic F := elevenSelmerGenerator_minpoly ▸ minpoly.monic (IsIntegral.of_finite ℚ b)

theorem absolute_degree : natDegree F = 25 := by
  unfold elevenAbsolutePolynomial
  compute_degree <;> decide

local instance : Fact (Irreducible F) :=
  ⟨elevenSelmerGenerator_minpoly ▸ minpoly.irreducible (IsIntegral.of_finite ℚ b)⟩

/-- Identify the absolute root presentation with the actual number field. -/
noncomputable def absoluteEquiv : AdjoinRoot F ≃ₐ[ℚ] L :=
  AdjoinRoot.equiv' F elevenAbsolutePowerBasis
    (by rw [elevenAbsolutePowerBasis_gen, elevenSelmerGenerator_minpoly, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self])
    (by rw [elevenAbsolutePowerBasis_gen, ← elevenSelmerGenerator_minpoly, minpoly.aeval])

theorem absoluteEquiv_mk (G : ℚ[X]) : absoluteEquiv (AdjoinRoot.mk F G) = aeval b G := by
  change eval₂ (Algebra.ofId ℚ L).toRingHom elevenAbsolutePowerBasis.gen G = _
  rw [elevenAbsolutePowerBasis_gen]
  rfl

/-- Absolute norm in the degree-25 number field, for arbitrary rational polynomial input. -/
theorem norm_aeval (G : ℚ[X]) : Algebra.norm ℚ (aeval b G) = resultant F G := by
  rw [← absoluteEquiv_mk, Algebra.norm_eq_of_algEquiv absoluteEquiv]
  exact norm_mk_eq_resultant absolute_monic G

/-- The witness archive uses x = −b. -/
noncomputable def archiveX : 𝓞 L := -elevenSelmerIntegral

@[simp] theorem archiveX_val : (archiveX : L) = -b := rfl

/-- Integral expression for x^5/2 in the real trace subfield. -/
noncomputable def archiveFifthHalf : 𝓞 L :=
  algebraMap (𝓞 ElevenRealField) (𝓞 L) (elevenRealTrace^4 - 3*elevenRealTrace^2 + 1)

theorem archiveFifthHalf_val : (archiveFifthHalf : L) = (-b)^5/2 := by
  change algebraMap ElevenRealField L (realTraceElement^4 - 3*realTraceElement^2 + 1) = _
  rw [show (-b)^5 = - b^5 by ring, elevenSelmerGenerator_pow]
  simp only [elevenRadicand, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

/-- Evaluate an arbitrary finite integer combination of x^r(x^5/2)^j in the integer ring. -/
noncomputable def archiveSum {ι : Type*} (s : Finset ι) (a : ι → ℤ) (r j : ι → ℕ) : 𝓞 L :=
  ∑ i ∈ s, (a i : 𝓞 L) * archiveX ^ r i * archiveFifthHalf ^ j i

theorem archiveSum_val {ι : Type*} (s : Finset ι) (a : ι → ℤ) (r j : ι → ℕ) :
    (archiveSum s a r j : L) = ∑ i ∈ s, (a i : L) / 2^(j i) * (-b)^(5*j i + r i) := by
  change algebraMap (𝓞 L) L (∑ i ∈ s, (a i : 𝓞 L) * archiveX ^ r i * archiveFifthHalf ^ j i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_pow, map_intCast]
  change (a i : L) * (-b)^r i * (archiveFifthHalf : L)^j i = _
  rw [archiveFifthHalf_val, div_pow, pow_add, pow_mul]
  ring

/-- The ideal of any witness with prime absolute norm is a prime over that rational prime. -/
theorem witness_prime_over (w : 𝓞 L) (p : ℕ) (hp : p.Prime)
    (hn : (span {w}).absNorm = p) :
    span {w} ∈ (span {(p : ℤ)}).primesOver (𝓞 L) := by
  have hprime : (span {w}).absNorm.Prime := hn ▸ hp
  exact ⟨isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hprime),
    ⟨by simpa only [hn] using span_singleton_absNorm hprime⟩⟩

/-- B12 line 6, with norm +11. -/
noncomputable def witness11 : 𝓞 L := archiveX + 1

theorem witness11_cleared : aeval elevenSelmerIntegral (1 - X : ℤ[X]) = witness11 := by
  rw [map_sub, map_one, aeval_X]
  change 1 - elevenSelmerIntegral = -elevenSelmerIntegral + 1
  ring

theorem norm_witness11 : Algebra.norm ℚ (witness11 : L) = 11 := by
  let g := (X - C 1 : ℚ[X])
  have hg : g.natDegree = 1 := natDegree_X_sub_C 1
  have hn := norm_signed_mk (f := F) absolute_monic g
  have he : absoluteEquiv ((-1 : AdjoinRoot F)^g.natDegree * AdjoinRoot.mk F g) = (witness11 : L) := by
    rw [map_mul, map_pow, map_neg, map_one, hg, pow_one, absoluteEquiv_mk]
    change -1 * aeval b (X - C 1) = -b + 1
    rw [map_sub, aeval_X, aeval_C, map_one]
    ring
  rw [← he, Algebra.norm_eq_of_algEquiv absoluteEquiv]
  refine hn.trans ?_
  change resultant (X-C 1) F g.natDegree (natDegree F) = _
  rw [hg, resultant_X_sub_C_left _ _ _ le_rfl]
  norm_num [elevenAbsolutePolynomial]

theorem absNorm_witness11 : (span {witness11}).absNorm = 11 := by
  have h : (Algebra.norm ℤ witness11 : ℤ) = 11 := by
    exact_mod_cast (Algebra.coe_norm_int witness11).trans norm_witness11
  rw [absNorm_span_singleton, h]
  decide

theorem prime_over_witness11 : span {witness11} ∈ (span {(11 : ℤ)}).primesOver (𝓞 L) :=
  witness_prime_over witness11 11 (by decide) absNorm_witness11

/-- B12 line 1633, with x = −b: −x^5/2 + x^3. -/
noncomputable def witness12473 : 𝓞 L := -archiveFifthHalf + archiveX^3

theorem witness12473_val :
    (witness12473 : L) = -(((-b)^5)/2) + (-b)^3 := by
  change -(archiveFifthHalf : L) + (-b)^3 = _
  rw [archiveFifthHalf_val]

theorem witness12473_cleared :
    aeval elevenSelmerIntegral (X^5 - 2*X^3 : ℤ[X]) = 2*witness12473 := by
  simp only [map_sub, map_pow, aeval_X, map_mul, map_ofNat]
  apply Subtype.ext
  change b^5 - 2*b^3 = 2*(witness12473 : L)
  rw [witness12473_val]
  ring

private theorem quadratic_norm : Algebra.norm ℚ (b^2-2) = 12772352 := by
  let q := (X^2 - C 2 : ℚ[X])
  let r : ℚ := -161/82
  let g := (C 2624 * (X-C r) : ℚ[X])
  have hq : q.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) _
  have hg : g.natDegree = 1 := by
    rw [show g = C 2624 * (X - C r) by rfl, natDegree_C_mul (by norm_num), natDegree_X_sub_C]
  have hm : q.Monic := monic_X_pow_sub_C _ (by decide)
  have hrem : resultant q F = resultant q g := by
    let E := AlgebraicClosure ℚ
    apply (algebraMap ℚ E).injective
    rw [algebraMap_resultant E hm, algebraMap_resultant E hm]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    have h2 : x^2 = 2 := by simpa [q, sub_eq_zero] using (mem_aroots.mp hx).2
    have h3 : x^3 = 2*x := by linear_combination x*h2
    have h4 : x^4 = 4 := by linear_combination (x^2+2)*h2
    have h5 : x^5 = 4*x := by linear_combination (x^3+2*x)*h2
    change aeval x elevenAbsolutePolynomial = aeval x (C 2624*(X-C r))
    simp only [elevenAbsolutePolynomial, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X, aeval_C]
    calc
      _ = (x^5)^5 + 6*(x^5)^4 - 12*(x^5)^3 - 32*(x^5)^2 + 16*(x^5) + 32 := by ring
      _ = _ := by
        rw [h5]
        norm_num [r]
        ring_nf
        rw [h5, h4, h3, h2]
        ring
  calc
    _ = resultant F q := by simpa [q] using norm_aeval q
    _ = resultant q F := by
      simpa only [absolute_degree, hq, show (-1:ℚ)^(25*2) = 1 by norm_num, one_mul]
        using resultant_comm F q (natDegree F) q.natDegree
    _ = resultant q g := hrem
    _ = _ := by
      change resultant q (C 2624*(X-C r)) q.natDegree g.natDegree = _
      rw [hq, hg, resultant_C_mul_right, resultant_X_sub_C_right q 2 r hq.le]
      norm_num [q, r]

theorem norm_witness12473 : Algebra.norm ℚ (witness12473 : L) = -12473 := by
  have hb : Algebra.norm ℚ b = -32 := by
    have h := norm_aeval (X - C 0)
    rw [map_sub, aeval_X, aeval_C, map_zero, sub_zero, natDegree_X_sub_C,
      resultant_X_sub_C_right F (natDegree F) 0 le_rfl, absolute_degree] at h
    norm_num [elevenAbsolutePolynomial] at h
    exact h
  have htwo : Algebra.norm ℚ (2 : L) = 2^25 := by
    simpa only [map_ofNat, elevenSelmerField_finrank] using
      (Algebra.norm_algebraMap (R := ℚ) (S := L) 2)
  have hw : (2 : L) * (witness12473 : L) = b^3 * (b^2-2) := by
    rw [witness12473_val]
    ring
  have hh := congrArg (Algebra.norm ℚ) hw
  rw [map_mul, map_mul, map_pow, htwo, hb, quadratic_norm] at hh
  linarith

theorem absNorm_witness12473 : (span {witness12473}).absNorm = 12473 := by
  have h : (Algebra.norm ℤ witness12473 : ℤ) = -12473 := by
    exact_mod_cast (Algebra.coe_norm_int witness12473).trans norm_witness12473
  rw [absNorm_span_singleton, h]
  decide

theorem prime_over_witness12473 :
    span {witness12473} ∈ (span {(12473 : ℤ)}).primesOver (𝓞 L) :=
  witness_prime_over witness12473 12473 (by norm_num) absNorm_witness12473

end Proofs.Beal.ElevenClassWitness
