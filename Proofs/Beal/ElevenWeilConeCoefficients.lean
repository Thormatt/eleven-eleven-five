module

public import Proofs.Beal.ElevenWeilClassSeries
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone

/-! # Fundamental-cone coefficients of the partial class zeta series -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilConeCoefficients

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units ElevenWeilClassSeries Submodule
open scoped nonZeroDivisors NumberField

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K

/-- Multiplying by J turns an ideal in the inverse class into a principal ideal divisible by J.
The new norm is the original norm times N(J). -/
def mulIdealEquiv (J : (Ideal O)⁰) (n : ℕ) :
    {I : ClassIdeals K (ClassGroup.mk0 J)⁻¹ // Ideal.absNorm I.1.1 = n} ≃
    {I : (Ideal O)⁰ // J.1 ∣ I.1 ∧ IsPrincipal I.1 ∧
      Ideal.absNorm I.1 = Ideal.absNorm J.1 * n} := by
  refine (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal O)⁰ => ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹)
    (fun I : (Ideal O)⁰ => Ideal.absNorm I.1 = n)).trans ?_
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine ((Equiv.dvd J).subtypeEquiv fun I => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal O)⁰ => J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp only [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul]
  have hnorm : 0 < Ideal.absNorm J.1 := Ideal.absNorm_pos_of_nonZeroDivisors J
  rw [mul_left_cancel_iff_of_pos hnorm, mul_eq_one_iff_inv_eq]
  exact and_congr eq_comm Iff.rfl

/-- At norm N(J)n, each inverse-class ideal of norm n has exactly the torsion-unit
multiplicity in the fundamental cone. -/
def coneEquiv (J : (Ideal O)⁰) (n : ℕ) :
    {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) = ↑(Ideal.absNorm J.1 * n)} ≃
      {I : ClassIdeals K (ClassGroup.mk0 J)⁻¹ // Ideal.absNorm I.1.1 = n} × torsion K :=
  (idealSetEquivNorm K J _).trans ((mulIdealEquiv K J n).symm.prodCongr (Equiv.refl _))

/-- Every actual cone point lies in one and only one of the normalized norm fibers. -/
theorem existsUnique_norm_index (J : (Ideal O)⁰) (a : idealSet K J) :
    ∃! n : ℕ, mixedEmbedding.norm (a : mixedSpace K) = ↑(Ideal.absNorm J.1 * n) := by
  let m := intNorm (idealSetEquiv K J a).1
  have hm : mixedEmbedding.norm (a : mixedSpace K) = (m : ℝ) :=
    (intNorm_idealSetEquiv_apply a).symm
  obtain ⟨⟨I, hdiv, _, hnorm⟩, _⟩ := idealSetEquivNorm K J m ⟨a, hm⟩
  obtain ⟨A, hA⟩ := hdiv
  rw [hA, map_mul] at hnorm
  refine ⟨Ideal.absNorm A, hm.trans (congrArg (Nat.cast : ℕ → ℝ) hnorm.symm), ?_⟩
  intro n hn
  rw [hm, ← hnorm, Nat.cast_inj] at hn
  exact ((mul_left_cancel_iff_of_pos (Ideal.absNorm_pos_of_nonZeroDivisors J)).mp hn).symm

/-- Coefficients indexed by the norm divided by N(J). -/
def coneCount (J : (Ideal O)⁰) (n : ℕ) : ℕ :=
  Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) = ↑(Ideal.absNorm J.1 * n)}

theorem coneCount_eq (J : (Ideal O)⁰) (n : ℕ) :
    coneCount K J n = torsionOrder K * classCount K (ClassGroup.mk0 J)⁻¹ n := by
  rw [coneCount, Nat.card_congr (coneEquiv K J n), Nat.card_prod, Nat.mul_comm]
  rfl

private theorem coneCoeff_eq_smul (J : (Ideal O)⁰) :
    (fun n => (coneCount K J n : ℂ)) =
      (torsionOrder K : ℂ) • (fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)) := by
  funext n
  simp [coneCount_eq]

/-- Absolute convergence of the normalized cone coefficient series to the right of one. -/
theorem coneCoeff_summable (J : (Ideal O)⁰) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (coneCount K J n : ℂ)) s := by
  rw [coneCoeff_eq_smul]
  exact (classCoeff_summable K _ hs).smul _

/-- The cone series with norm N(J)n indexed by n equals the torsion order times the
partial zeta series for the ordinary inverse ideal class. -/
theorem coneLSeries_eq (J : (Ideal O)⁰) (s : ℂ) :
    LSeries (fun n => (coneCount K J n : ℂ)) s = (torsionOrder K : ℂ) *
      LSeries (fun n => (classCount K (ClassGroup.mk0 J)⁻¹ n : ℂ)) s := by
  rw [coneCoeff_eq_smul, LSeries_smul]

end Proofs.Beal.ElevenWeilConeCoefficients
