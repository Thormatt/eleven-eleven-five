module

public import Proofs.Beal.ElevenPrincipalKummer
public import Proofs.Beal.ElevenBranchSymbol

/-! # The branch symbol kills every principal norm modulo squares

If the branch polynomial divides the norm, the element lies in the principal ideal `(y)`.
Dividing by `y` lowers the degree of the norm by five and leaves its branch symbol unchanged.
This extends the root-evaluation result to principal ideals meeting the branch point.
-/

@[expose] public section

namespace Proofs.Beal.ElevenNormSymbol

open Polynomial ElevenAffineRing ElevenBranchSymbol ElevenPrincipalKummer
open scoped nonZeroDivisors

variable {k : Type*} [Field k] {c : k}

/-- The polynomial norm of a nonzero affine function, as a nonzero polynomial. -/
noncomputable def normNonzero (z : CoordinateRing c) (hz : z ≠ 0) : k[X]⁰ :=
  ⟨z.norm, mem_nonZeroDivisors_of_ne_zero ((ElevenAffineNorm.norm_eq_zero_iff z).not.mpr hz)⟩

theorem normNonzero_mul (z w : CoordinateRing c) (hz : z ≠ 0) (hw : w ≠ 0) :
    normNonzero (z*w) (mul_ne_zero hz hw) = normNonzero z hz * normNonzero w hw :=
  Subtype.ext (map_mul QuadraticAlgebra.norm z w)

theorem norm_ordinate (c : k) : (ordinate c).norm = -(branchPolynomial c) := by
  rw [ElevenAffineNorm.norm_formula]
  simp [ordinate, branchPolynomial]

variable [hF : Fact (Irreducible (branchPolynomial c))]

private theorem root_pow : (AdjoinRoot.root (branchPolynomial c)) ^ 5 =
    algebraMap k (AdjoinRoot (branchPolynomial c)) c := by
  have he : aeval (AdjoinRoot.root (branchPolynomial c)) (branchPolynomial c) = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [branchPolynomial, sub_eq_zero] using he

/-- The branch factor of a norm is detected exactly by the principal branch ideal. -/
theorem branch_dvd_norm_iff (z : CoordinateRing c) :
    branchPolynomial c ∣ z.norm ↔ z ∈ branchIdeal c := by
  rw [← AdjoinRoot.mk_eq_zero, ← branchReduction_ker, RingHom.mem_ker, branchReduction_apply]
  have he := aeval_norm (AdjoinRoot.root (branchPolynomial c)) (root_pow (c := c)) z
  simp only [AdjoinRoot.aeval_eq] at he
  rw [he]
  simp

private theorem ordinate_ne_zero (c : k) : ordinate c ≠ 0 := by
  intro h
  have he := congrArg QuadraticAlgebra.im h
  simp [ordinate] at he

private theorem symbol_ordinate :
    symbol (branchPolynomial c) (normNonzero (ordinate c) (ordinate_ne_zero c)) = 1 := by
  let n : k[X]⁰ := ⟨C ((-1 : kˣ) : k), mem_nonZeroDivisors_of_ne_zero (by simp)⟩
  let f : k[X]⁰ := ⟨branchPolynomial c, mem_nonZeroDivisors_of_ne_zero hF.out.ne_zero⟩
  have he : normNonzero (ordinate c) (ordinate_ne_zero c) = n*f := by
    apply Subtype.ext
    change (ordinate c).norm = C ((-1 : kˣ) : k) * branchPolynomial c
    simp [norm_ordinate]
  rw [he, map_mul, show symbol (branchPolynomial c) n = 1 from symbol_constant _ (-1 : kˣ),
    show symbol (branchPolynomial c) f = 1 from symbol_branch _, mul_one]

/-- Every principal norm has square branch symbol, including norms divisible by the branch quintic. -/
theorem symbol_norm_isSquare (z : CoordinateRing c) (hz : z ≠ 0) :
    IsSquare (symbol (branchPolynomial c) (normNonzero z hz)) := by
  suffices H : ∀ n : ℕ, ∀ z : CoordinateRing c, z.norm.natDegree = n → ∀ hz : z ≠ 0,
      IsSquare (symbol (branchPolynomial c) (normNonzero z hz)) from H _ z rfl hz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hn hz
    by_cases hd : branchPolynomial c ∣ z.norm
    · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp ((branch_dvd_norm_iff z).mp hd)
      change z = ordinate c * w at hw
      have hw0 : w ≠ 0 := fun h => hz (by simp [hw, h])
      have hwN : w.norm ≠ 0 := (ElevenAffineNorm.norm_eq_zero_iff w).not.mpr hw0
      have hdeg : z.norm.natDegree = 5 + w.norm.natDegree := by
        rw [hw, map_mul, norm_ordinate, natDegree_mul (neg_ne_zero.mpr hF.out.ne_zero) hwN,
          natDegree_neg, show (branchPolynomial c).natDegree = 5 from natDegree_X_pow_sub_C c]
      have hsmall : w.norm.natDegree < n := by omega
      subst z
      rw [normNonzero_mul _ _ (ordinate_ne_zero c) hw0, map_mul, symbol_ordinate, one_mul]
      exact ih _ hsmall w rfl hw0
    · apply Units.isSquare_coe_iff.mp
      rw [symbol_of_not_dvd (branchPolynomial c) _ hd]
      simpa only [signedValue, normNonzero, normalizedValue, AdjoinRoot.aeval_eq] using
        normalizedValue_norm_isSquare (AdjoinRoot.root (branchPolynomial c)) (root_pow (c := c)) z

theorem symbol_norm_isSquare_coe (z : CoordinateRing c) (hz : z ≠ 0) :
    IsSquare (symbol (branchPolynomial c) (normNonzero z hz) : AdjoinRoot (branchPolynomial c)) :=
  Units.isSquare_coe_iff.mpr (symbol_norm_isSquare z hz)

/-- The transferred symbol in the concrete degree-25 branch field also kills principal norms. -/
theorem elevenSymbol_norm_isSquare (z : CoordinateRing elevenCurveConstant) (hz : z ≠ 0) :
    IsSquare (elevenSymbol (normNonzero z hz)) := by
  let _ : Fact (Irreducible (branchPolynomial elevenCurveConstant)) := ⟨elevenCurve_quintic_irreducible⟩
  exact (symbol_norm_isSquare z hz).map (Units.map elevenCurveRootEquiv.toRingHom.toMonoidHom)

end Proofs.Beal.ElevenNormSymbol
