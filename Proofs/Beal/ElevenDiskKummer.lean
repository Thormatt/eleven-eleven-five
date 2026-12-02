module

public import Proofs.Beal.ElevenAffinePoints
public import Proofs.Beal.ElevenBranchSymbol
public import Proofs.Beal.ElevenSelmerUnits
public import Proofs.Beal.ElevenKummerHom

/-! # Point and disk values for the odd-degree descent -/

@[expose] public section

namespace Proofs.Beal.ElevenDiskKummer

open Polynomial ElevenAffineRing ElevenAffinePoints ElevenBranchSymbol ElevenSelmerUnits
open scoped nonZeroDivisors

variable {k : Type*} [Field k] (c : k) [Fact (Irreducible (branchPolynomial c))]

omit [Fact (Irreducible (branchPolynomial c))] in
private theorem branch_not_dvd_linear (a : k) : ¬branchPolynomial c ∣ X - C a := by
  intro hd
  have hn := natDegree_le_of_dvd hd (X_sub_C_ne_zero a)
  simp [branchPolynomial] at hn

/-- The unit represented by the linear norm polynomial of a point ideal. -/
noncomputable def pointFactor (a : k) : (AdjoinRoot (branchPolynomial c))ˣ :=
  symbol (branchPolynomial c) ⟨X - C a, mem_nonZeroDivisors_iff_ne_zero.mpr (X_sub_C_ne_zero a)⟩

/-- The signed evaluation of the linear polynomial is the usual Kummer value x minus theta. -/
theorem pointFactor_val (a : k) :
    (pointFactor c a : AdjoinRoot (branchPolynomial c)) =
      algebraMap k (AdjoinRoot (branchPolynomial c)) a - AdjoinRoot.root (branchPolynomial c) := by
  unfold pointFactor
  rw [symbol_of_not_dvd _ _ (branch_not_dvd_linear c a)]
  simp [signedValue, AdjoinRoot.algebraMap_eq]

local instance : Fact (Irreducible (branchPolynomial elevenCurveConstant)) :=
  ⟨elevenCurve_quintic_irreducible⟩

local instance : IsDedekindDomain (CoordinateRing elevenCurveConstant) :=
  ElevenAffineDedekind.quintic_isDedekindDomain elevenCurveConstant elevenCurveConstant_ne_zero

/-- The nonzero field element used by the Kummer map at an affine point. -/
noncomputable def elevenPointUnit (a : ElevenRealField) : ElevenSelmerFieldˣ :=
  elevenSymbol ⟨X - C a, mem_nonZeroDivisors_iff_ne_zero.mpr (X_sub_C_ne_zero a)⟩

theorem elevenPointUnit_val (a : ElevenRealField) :
    (elevenPointUnit a : ElevenSelmerField) = algebraMap ElevenRealField ElevenSelmerField a -
      elevenSelmerTheta := by
  change elevenCurveRootEquiv (pointFactor elevenCurveConstant a : _) = _
  rw [pointFactor_val, map_sub, AlgEquiv.commutes]
  congr 1
  change aeval elevenSelmerTheta (X : ElevenRealField[X]) = elevenSelmerTheta
  exact aeval_X _

theorem elevenKummer_point {a b : ElevenRealField} (h : b^2 = a^5-elevenCurveConstant) :
    ElevenKummerHom.elevenKummerHom (elevenPointClass h) =
      squareClass ElevenSelmerField (elevenPointUnit a) := by
  have hy : b ≠ 0 := by
    intro hb
    apply elevenCurve_quintic_irreducible.not_isRoot_of_natDegree_ne_one (by
      rw [natDegree_X_pow_sub_C]; decide)
    simpa [IsRoot, hb] using h.symm
  exact ElevenKummerHom.elevenKummerHom_mk0_of_relNorm _ _ (pointIdeal_relNorm h
    (mul_ne_zero (by norm_num) hy))

/-- The ideal class of the disk point minus the class of the central point. -/
noncomputable def diskDivisor (u : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1) :
    ClassGroup (CoordinateRing elevenCurveConstant) :=
  elevenPointClass (eleven_monic_point_of_disk u z h) /
    elevenPointClass (eleven_monic_point_of_disk 1 0 (by norm_num))

private theorem squareClass_div_eq_mul {L : Type*} [Field L] (a b : Lˣ) :
    squareClass L (a / b) = squareClass L (a*b) := by
  have hb : (squareClass L b)^2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩
  have hi : (squareClass L b)⁻¹ = squareClass L b := by
    apply inv_eq_of_mul_eq_one_left
    simpa [pow_two] using hb
  rw [_root_.map_div, map_mul, div_eq_mul_inv, hi]

/-- The Kummer class of the actual disk divisor is the product of the two signed
linear factors in the degree-25 field. -/
theorem elevenKummer_disk (u : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1) :
    ElevenKummerHom.elevenKummerHom (diskDivisor u z h) =
      squareClass ElevenSelmerField (elevenPointUnit ((2-realTraceElement)*u) *
        elevenPointUnit (2-realTraceElement)) := by
  rw [diskDivisor, _root_.map_div, elevenKummer_point, elevenKummer_point, ← _root_.map_div]
  simpa only [mul_one] using squareClass_div_eq_mul (elevenPointUnit ((2-realTraceElement)*u))
    (elevenPointUnit ((2-realTraceElement)*1))

end Proofs.Beal.ElevenDiskKummer
