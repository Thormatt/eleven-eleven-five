module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The ordinary ideal-class sign-character Dirichlet series

Ideals in every ordinary class have the same asymptotic density when ordered by
absolute norm. Their partial zeta series therefore give the same limit after
multiplication by `s − 1` as real `s` decreases to one. The common term cancels
for a nontrivial class character.
-/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilClassSeries

open Filter Finset Asymptotics NumberField NumberField.InfinitePlace NumberField.Units
open scoped Topology NumberField nonZeroDivisors Real

variable (L : Type*) [Field L] [NumberField L]
local notation "O" => 𝓞 L

/-- Nonzero integral ideals in the ordinary class `C`. -/
abbrev ClassIdeals (C : ClassGroup O) := {I : (Ideal O)⁰ // ClassGroup.mk0 I = C}

/-- Number of nonzero integral ideals in class `C` of absolute norm `n`. -/
def classCount (C : ClassGroup O) (n : ℕ) : ℕ :=
  Nat.card {I : ClassIdeals L C // Ideal.absNorm I.1.1 = n}

/-- Common linear density of the integral ideals in each ordinary ideal class. -/
def classDensity : ℝ :=
  (2 ^ nrRealPlaces L * (2 * π) ^ nrComplexPlaces L * regulator L) /
    (torsionOrder L * Real.sqrt |discr L|)

private theorem sum_classCount (C : ClassGroup O) (n : ℕ) :
    ∑ k ∈ Icc 1 n, classCount L C k =
      Nat.card {I : (Ideal O)⁰ // Ideal.absNorm I.1 ≤ n ∧ ClassGroup.mk0 I = C} := by
  let N : ClassIdeals L C → ℕ := fun I ↦ Ideal.absNorm I.1.1
  have hf (k : ℕ) : {I : ClassIdeals L C | N I = k}.Finite := by
    exact ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := O) k).preimage
      (Subtype.val_injective.comp Subtype.val_injective).injOn)
  change ∑ k ∈ Icc 1 n, Nat.card {I : ClassIdeals L C // N I = k} = _
  rw [← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ hf k)]
  apply Nat.card_congr
  exact
    { toFun := fun I ↦ ⟨I.1.1, (Finset.mem_Icc.mp I.2).2, I.1.2⟩
      invFun := fun I ↦ ⟨⟨I.1, I.2.2⟩, Finset.mem_Icc.mpr
        ⟨Ideal.absNorm_pos_of_nonZeroDivisors I.1, I.2.1⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem tendsto_sum_classCount_div (C : ClassGroup O) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, (classCount L C k : ℝ)) / n)
      atTop (𝓝 (classDensity L)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop L C).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, sum_classCount]

theorem classCoeff_summable (C : ClassGroup O) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (classCount L C n : ℂ)) s := by
  change LSeriesSummable (fun n ↦ ((classCount L C n : ℝ) : ℂ)) s
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg _ (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using tendsto_sum_classCount_div L C)

/-- The partial zeta of each ordinary class has the same real right-hand residue limit. -/
theorem tendsto_sub_one_mul_partial (C : ClassGroup O) :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * LSeries (fun n ↦ (classCount L C n : ℂ)) s)
      (𝓝[>] 1) (𝓝 (classDensity L : ℂ)) := by
  simpa using LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
    (fun n ↦ (classCount L C n : ℝ)) (tendsto_sum_classCount_div L C) (fun _ ↦ Nat.cast_nonneg _)

/-- The sign character regarded as a complex-valued group character. -/
def complexSign (χ : ClassGroup O →* ℤˣ) : ClassGroup O →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp χ)

/-- Signed norm coefficient, grouping the ideals of norm `n` by their ordinary class. -/
def signedCoeff (χ : ClassGroup O →* ℤˣ) : ℕ → ℂ :=
  ∑ C : ClassGroup O, complexSign L χ C • (fun n ↦ (classCount L C n : ℂ))

theorem signedCoeff_apply (χ : ClassGroup O →* ℤˣ) (n : ℕ) :
    signedCoeff L χ n = ∑ C : ClassGroup O, ((χ C : ℤ) : ℂ) * classCount L C n := by
  simp [signedCoeff, Finset.sum_apply, complexSign]

/-- The finite fiber of nonzero integral ideals of absolute norm `n`. -/
abbrev NormIdeals (n : ℕ) := {I : (Ideal O)⁰ // Ideal.absNorm I.1 = n}

instance (n : ℕ) : Fintype (NormIdeals L n) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := O) n).preimage
    Subtype.val_injective.injOn).fintype

/-- Each ideal of norm `n` contributes its own character value exactly once. -/
theorem signedCoeff_eq_sum_ideals (χ : ClassGroup O →* ℤˣ) (n : ℕ) :
    signedCoeff L χ n =
      ∑ I : NormIdeals L n, ((χ (ClassGroup.mk0 I.1) : ℤ) : ℂ) := by
  classical
  let cls : NormIdeals L n → ClassGroup O := fun I ↦ ClassGroup.mk0 I.1
  rw [signedCoeff_apply, ← Fintype.sum_fiberwise cls]
  apply Finset.sum_congr rfl
  intro C _
  have he : {I : ClassIdeals L C // Ideal.absNorm I.1.1 = n} ≃
      {I : NormIdeals L n // cls I = C} :=
    { toFun := fun I ↦ ⟨⟨I.1.1, I.2⟩, I.1.2⟩
      invFun := fun I ↦ ⟨⟨I.1.1, I.2⟩, I.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc : classCount L C n = Fintype.card {I : NormIdeals L n // cls I = C} :=
    (Nat.card_congr he).trans Nat.card_eq_fintype_card
  simp only [hc]
  symm
  calc
    _ = ∑ _I : {I : NormIdeals L n // cls I = C}, ((χ C : ℤ) : ℂ) :=
      Finset.sum_congr rfl fun I _ ↦ congrArg (fun x ↦ ((χ x : ℤ) : ℂ)) I.2
    _ = _ := by simp [mul_comm]

/-- Ordinary unramified ideal-class Dirichlet series with sign character `χ`. -/
def classLSeries (χ : ClassGroup O →* ℤˣ) (s : ℂ) : ℂ := LSeries (signedCoeff L χ) s

/-- Absolute convergence on the half-plane `1 < Re(s)`. -/
theorem signedCoeff_summable (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (signedCoeff L χ) s :=
  LSeriesSummable.sum fun C _ ↦ (classCoeff_summable L C hs).smul _

/-- The norms of the Dirichlet series terms are summable on the same half-plane. -/
theorem signedCoeff_norm_summable (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term (signedCoeff L χ) s n‖) :=
  summable_norm_iff.mpr (signedCoeff_summable L χ hs)

/-- The signed series is the finite character-weighted sum of partial zeta series. -/
theorem classLSeries_eq_sum (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    classLSeries L χ s =
      ∑ C : ClassGroup O, complexSign L χ C * LSeries (fun n ↦ (classCount L C n : ℂ)) s := by
  unfold classLSeries signedCoeff
  rw [LSeries_sum (fun C _ ↦ (classCoeff_summable L C hs).smul (complexSign L χ C))]
  simp only [LSeries_smul]

private theorem sum_complexSign (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) :
    ∑ C, complexSign L χ C = 0 := by
  apply sum_hom_units_eq_zero
  intro he
  apply hχ
  ext C
  have h : ((χ C : ℤ) : ℂ) = 1 := congrArg (fun f : ClassGroup O →* ℂ ↦ f C) he
  change (χ C : ℤ) = 1
  exact_mod_cast h

/-- For a nontrivial ordinary sign character, `(s−1)L(s,χ)` tends to zero along real `s > 1`. -/
theorem tendsto_sub_one_mul_classLSeries (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * classLSeries L χ s) (𝓝[>] 1) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun C _ ↦
    (tendsto_sub_one_mul_partial L C).const_mul (complexSign L χ C))
  rw [← Finset.sum_mul, sum_complexSign L χ hχ, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [classLSeries_eq_sum L χ (s := (s : ℂ)) (by exact hs), Finset.mul_sum]
  exact Finset.sum_congr rfl fun C _ ↦ by ring

end Proofs.Beal.ElevenWeilClassSeries
