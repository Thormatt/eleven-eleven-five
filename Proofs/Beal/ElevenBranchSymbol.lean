module

public import Proofs.Beal.ElevenAffineRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # A multiplicative polynomial symbol at the branch prime

Remove the full power of the irreducible branch polynomial before evaluating
at its root. The leading coefficient normalizes the remaining polynomial to
monic, and the degree sign gives the orientation used for an abscissa divisor.
-/

@[expose] public section

namespace Proofs.Beal.ElevenBranchSymbol

open Polynomial
open scoped nonZeroDivisors

variable {k : Type*} [Field k] (F : k[X]) [hF : Fact (Irreducible F)]

theorem finiteOrder (p : k[X]⁰) : FiniteMultiplicity F (p : k[X]) :=
  hF.out.prime.finiteMultiplicity_iff_ne_zero.mpr (nonZeroDivisors.coe_ne_zero p)

/-- The factor remaining after removing the full power of the branch polynomial. -/
noncomputable def branchFreePart (p : k[X]⁰) : k[X] :=
  (finiteOrder F p).exists_eq_pow_mul_and_not_dvd.choose

theorem factor_branchFreePart (p : k[X]⁰) :
    (p : k[X]) = F ^ multiplicity F (p : k[X]) * branchFreePart F p :=
  (finiteOrder F p).exists_eq_pow_mul_and_not_dvd.choose_spec.1

theorem not_dvd_branchFreePart (p : k[X]⁰) : ¬ F ∣ branchFreePart F p :=
  (finiteOrder F p).exists_eq_pow_mul_and_not_dvd.choose_spec.2

theorem branchFreePart_ne_zero (p : k[X]⁰) : branchFreePart F p ≠ 0 := by
  intro h
  exact not_dvd_branchFreePart F p (h ▸ dvd_zero F)

/-- Any factorization with branch-free cofactor computes the same cofactor. -/
theorem branchFreePart_eq_of_factor (p : k[X]⁰) {n : ℕ} {q : k[X]}
    (hp : (p : k[X]) = F ^ n * q) (hq : ¬ F ∣ q) : branchFreePart F p = q := by
  have hfin := finiteOrder F p
  rw [hp] at hfin
  have hn : multiplicity F (p : k[X]) = n := by
    rw [hp, multiplicity_mul hF.out.prime hfin, multiplicity_pow_self_of_prime hF.out.prime,
      multiplicity_eq_zero_of_not_dvd hq, add_zero]
  have h := factor_branchFreePart F p
  rw [hn] at h
  exact mul_left_cancel₀ (pow_ne_zero n hF.out.ne_zero) (h.symm.trans hp)

theorem branchFreePart_eq_of_not_dvd (p : k[X]⁰) (hp : ¬ F ∣ (p : k[X])) :
    branchFreePart F p = (p : k[X]) :=
  branchFreePart_eq_of_factor F p (n := 0) (by simp) hp

theorem branchFreePart_mul (p r : k[X]⁰) :
    branchFreePart F (p * r) = branchFreePart F p * branchFreePart F r := by
  apply branchFreePart_eq_of_factor F _ (n := multiplicity F (p : k[X]) + multiplicity F (r : k[X]))
  · change (p : k[X]) * (r : k[X]) = _
    calc
      _ = (F ^ multiplicity F (p : k[X]) * branchFreePart F p) *
          (F ^ multiplicity F (r : k[X]) * branchFreePart F r) :=
        congrArg₂ (· * ·) (factor_branchFreePart F p) (factor_branchFreePart F r)
      _ = _ := by rw [pow_add]; ac_rfl
  · intro h
    exact (hF.out.prime.dvd_mul.mp h).elim (not_dvd_branchFreePart F p) (not_dvd_branchFreePart F r)

/-- Signed evaluation of the monic normalization of a polynomial at the branch root. -/
noncomputable def signedValue (q : k[X]) : AdjoinRoot F :=
  (-1) ^ q.natDegree * AdjoinRoot.mk F q / algebraMap k (AdjoinRoot F) q.leadingCoeff

theorem signedValue_ne_zero {q : k[X]} (hq : ¬ F ∣ q) : signedValue F q ≠ 0 := by
  have hq0 : q ≠ 0 := fun h => hq (h ▸ dvd_zero F)
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (AdjoinRoot.mk_eq_zero.not.mpr hq))
    ((map_ne_zero (algebraMap k (AdjoinRoot F))).mpr (leadingCoeff_ne_zero.mpr hq0))

theorem signedValue_mul {p r : k[X]} (hp : p ≠ 0) (hr : r ≠ 0) :
    signedValue F (p * r) = signedValue F p * signedValue F r := by
  simp only [signedValue, natDegree_mul hp hr, leadingCoeff_mul, map_mul, pow_add,
    div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- Multiplicative symbol on all nonzero polynomials, including multiples of the branch quintic. -/
noncomputable def symbol : k[X]⁰ →* (AdjoinRoot F)ˣ where
  toFun p := Units.mk0 (signedValue F (branchFreePart F p))
    (signedValue_ne_zero F (not_dvd_branchFreePart F p))
  map_one' := by
    apply Units.ext
    change signedValue F (branchFreePart F 1) = 1
    have h : ¬ F ∣ (1 : k[X]) := fun hd => hF.out.not_isUnit (isUnit_iff_dvd_one.mpr hd)
    rw [branchFreePart_eq_of_not_dvd F 1 h]
    simp [signedValue]
  map_mul' p r := by
    apply Units.ext
    change signedValue F (branchFreePart F (p * r)) = _ * _
    rw [branchFreePart_mul, signedValue_mul F (branchFreePart_ne_zero F p) (branchFreePart_ne_zero F r)]
    rfl

theorem symbol_of_not_dvd (p : k[X]⁰) (hp : ¬ F ∣ (p : k[X])) :
    (symbol F p : AdjoinRoot F) = signedValue F (p : k[X]) := by
  change signedValue F (branchFreePart F p) = _
  rw [branchFreePart_eq_of_not_dvd F p hp]

/-- A coprime input can be evaluated directly at the root. -/
theorem symbol_of_isCoprime (p : k[X]⁰) (hp : IsCoprime F (p : k[X])) :
    (symbol F p : AdjoinRoot F) =
      (-1) ^ (p : k[X]).natDegree * aeval (AdjoinRoot.root F) (p : k[X]) /
        algebraMap k (AdjoinRoot F) (p : k[X]).leadingCoeff := by
  rw [symbol_of_not_dvd F p (fun hd => hF.out.not_isUnit (hp.isUnit_of_dvd hd)),
    AdjoinRoot.aeval_eq]
  rfl

/-- Evaluating any polynomial amounts to evaluating its branch-free cofactor. -/
theorem symbol_of_factor (p : k[X]⁰) {n : ℕ} {q : k[X]}
    (hp : (p : k[X]) = F ^ n * q) (hq : ¬ F ∣ q) :
    (symbol F p : AdjoinRoot F) = signedValue F q := by
  change signedValue F (branchFreePart F p) = _
  rw [branchFreePart_eq_of_factor F p hp hq]

/-- A nonzero constant has symbol one. -/
theorem symbol_constant (a : kˣ) :
    symbol F ⟨C (a : k), mem_nonZeroDivisors_of_ne_zero (by simp)⟩ = 1 := by
  have h : ¬ F ∣ C (a : k) := fun hd =>
    hF.out.not_isUnit (isUnit_of_dvd_unit hd (a.isUnit.map C))
  apply Units.ext
  rw [symbol_of_not_dvd F _ h]
  change signedValue F (C (a : k)) = 1
  simp [signedValue, ← AdjoinRoot.algebraMap_eq]

/-- The omitted branch factor has symbol one. -/
theorem symbol_branch :
    symbol F ⟨F, mem_nonZeroDivisors_of_ne_zero hF.out.ne_zero⟩ = 1 := by
  apply Units.ext
  change signedValue F (branchFreePart F ⟨F, mem_nonZeroDivisors_of_ne_zero hF.out.ne_zero⟩) = 1
  rw [branchFreePart_eq_of_factor F _ (n := 1) (q := 1) (by simp)
    (fun hd => hF.out.not_isUnit (isUnit_iff_dvd_one.mpr hd))]
  simp [signedValue]

/-- The symbol for the actual monic C3 model, with values in its absolute degree-25 field. -/
noncomputable def elevenSymbol : ElevenRealField[X]⁰ →* ElevenSelmerFieldˣ :=
  letI : Fact (Irreducible (ElevenAffineRing.branchPolynomial elevenCurveConstant)) :=
    ⟨elevenCurve_quintic_irreducible⟩
  (Units.map elevenCurveRootEquiv.toRingHom.toMonoidHom).comp
    (symbol (ElevenAffineRing.branchPolynomial elevenCurveConstant))

end Proofs.Beal.ElevenBranchSymbol
