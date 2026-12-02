module

public import Proofs.Beal.ElevenWeilConeCoefficients
public import Proofs.Beal.ElevenWeilUnitOrbits
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The norm series of the actual fundamental-cone elements -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilConeNormSeries

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units ElevenWeilUnitOrbits ElevenWeilClassSeries ElevenWeilConeCoefficients
open scoped Classical nonZeroDivisors NumberField

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K

/-- The norm power of the actual element of the ideal represented by a cone point. -/
def normTerm (J : (Ideal O)⁰) (s : ℂ) (c : idealSet K J) : ℂ :=
  ((|Algebra.norm ℚ ((coneElement K J c : O) : K)| : ℝ) : ℂ)^(-s)

private def fiber (J : (Ideal O)⁰) (n : ℕ) : Set (idealSet K J) :=
  {c | mixedEmbedding.norm (c : mixedSpace K) = ↑(Ideal.absNorm J.1 * n)}

private instance (J : (Ideal O)⁰) (n : ℕ) : Finite (fiber K J n) := by
  let C := (ClassGroup.mk0 J)⁻¹
  have h : {I : ClassIdeals K C | Ideal.absNorm I.1.1 = n}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := O) n).preimage
      (Subtype.val_injective.comp Subtype.val_injective).injOn
  let : Finite {I : ClassIdeals K C // Ideal.absNorm I.1.1 = n} := h.to_subtype
  exact Finite.of_injective _ (coneEquiv K J n).injective

private theorem term_on_fiber (J : (Ideal O)⁰) (n : ℕ) (s : ℂ) (c : fiber K J n) :
    normTerm K J s c.1 = (Ideal.absNorm J.1 : ℂ)^(-s) * (n : ℂ)^(-s) := by
  have hc := c.property
  change mixedEmbedding.norm (c.1 : mixedSpace K) = ↑(Ideal.absNorm J.1 * n) at hc
  rw [← embed_coneElement K J c.1, norm_eq_norm, Rat.cast_abs] at hc
  unfold normTerm
  rw [hc]
  simpa only [Complex.ofReal_natCast, Nat.cast_mul, Complex.ofReal_mul] using
    Complex.natCast_mul_natCast_cpow (Ideal.absNorm J.1) n (-s)

private theorem coeff_product (J : (Ideal O)⁰) (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (coneCount K J n : ℂ) * ((Ideal.absNorm J.1 : ℂ)^(-s) * (n : ℂ)^(-s)) =
      (Ideal.absNorm J.1 : ℂ)^(-s) * LSeries.term (fun n => (coneCount K J n : ℂ)) s n := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [LSeries.term_of_ne_zero' hs0, Complex.cpow_neg (n : ℂ)]
  ring

private theorem fiber_sum (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∑' c : fiber K J n, normTerm K J s c.1 =
      (Ideal.absNorm J.1 : ℂ)^(-s) * LSeries.term (fun n => (coneCount K J n : ℂ)) s n := by
  let : Fintype (fiber K J n) := Fintype.ofFinite _
  rw [← coeff_product K J n hs, tsum_fintype]
  simp only [term_on_fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

private theorem norm_fiber_sum (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∑' c : fiber K J n, ‖normTerm K J s c.1‖ =
      ‖(Ideal.absNorm J.1 : ℂ)^(-s) * LSeries.term (fun n => (coneCount K J n : ℂ)) s n‖ := by
  let : Fintype (fiber K J n) := Fintype.ofFinite _
  rw [← coeff_product K J n hs, tsum_fintype, norm_mul, Complex.norm_natCast]
  simp only [term_on_fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

/-- Absolute convergence over the individual cone points, with the ideal norm unscaled. -/
theorem summable_norm_normTerm (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable fun c => ‖normTerm K J s c‖ := by
  refine (summable_partition (s := fiber K J) (fun _ => norm_nonneg _)
    (existsUnique_norm_index K J)).mpr ⟨fun _ => .of_finite, ?_⟩
  simp_rw [norm_fiber_sum K J hs]
  have h : Summable (LSeries.term (fun n => (coneCount K J n : ℂ)) s) := coneCoeff_summable K J hs
  exact (h.mul_left ((Ideal.absNorm J.1 : ℂ)^(-s))).norm

theorem normTerm_summable (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (normTerm K J s) := (summable_norm_normTerm K J hs).of_norm

/-- The real positive series that majorizes the unfolded radial Mellin integral. -/
theorem summable_real_norm_power (J : (Ideal O)⁰) {t : ℝ} (ht : 1 < t) :
    Summable fun c : idealSet K J =>
      (|Algebra.norm ℚ ((coneElement K J c : O) : K)| : ℝ)^(-t) := by
  have h := summable_norm_normTerm K J (s := (t : ℂ)) ht
  apply h.congr
  intro c
  exact Complex.norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) (by
    simp only [Complex.neg_re, Complex.ofReal_re]
    linarith)

/-- The series of actual element norms equals the torsion multiplicity times the inverse-class
partial zeta series, with the exact power of the ideal norm. -/
theorem tsum_normTerm (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) :
    ∑' c, normTerm K J s c =
      (Ideal.absNorm J.1 : ℂ)^(-s) * (torsionOrder K : ℂ) *
        LSeries (fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)) s := by
  let e := Set.sigmaEquiv (fiber K J) (existsUnique_norm_index K J)
  have h := e.summable_iff.mpr (normTerm_summable K J hs)
  calc
    _ = ∑' i : (Σ n, fiber K J n), normTerm K J s i.2.1 := (e.tsum_eq _).symm
    _ = ∑' n, ∑' c : fiber K J n, normTerm K J s c.1 := h.tsum_sigma' (fun _ => .of_finite)
    _ = _ := by
      simp_rw [fiber_sum K J hs]
      rw [tsum_mul_left, mul_assoc]
      exact congrArg (fun a => (Ideal.absNorm J.1 : ℂ)^(-s) * a) (coneLSeries_eq K J s)

end Proofs.Beal.ElevenWeilConeNormSeries
