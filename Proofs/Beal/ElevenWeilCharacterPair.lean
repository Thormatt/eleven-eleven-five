module

public import Proofs.Beal.ElevenWeilNormalizedPair
public import Proofs.Beal.ElevenWeilClassSeries

/-! # The entire theta transform for a nontrivial ordinary ideal class character -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilCharacterPair

open NumberField NumberField.Units MeasureTheory Set Asymptotics Filter
open ElevenWeilNormalizedPair ElevenWeilClassSeries
open scoped Classical Topology NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]
local notation "O" => 𝓞 K

/-- The ideal summand indexed by C has Dirichlet coefficients in C. -/
def classIdeal (C : ClassGroup O) : (Ideal O)⁰ :=
  (ClassGroup.mk0_surjective C⁻¹).choose

theorem classIdeal_class (C : ClassGroup O) : (ClassGroup.mk0 (classIdeal K C))⁻¹ = C := by
  rw [classIdeal, (ClassGroup.mk0_surjective C⁻¹).choose_spec, inv_inv]

theorem sign_orthogonality (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) :
    ∑ C, complexSign K χ C = 0 := by
  apply sum_hom_units_eq_zero
  intro h
  apply hχ
  ext C
  have he : ((χ C : ℤ) : ℂ) = 1 := DFunLike.congr_fun h C
  change (χ C : ℤ) = 1
  exact_mod_cast he

/-- The normalized ideal pair for the summand indexed by C. -/
def classPair (C : ClassGroup O) := normalizedPair (FractionalIdeal.mk0 K (classIdeal K C))

variable {ι : Type*} [Fintype ι]

theorem sum_centered (w : ι → ℂ) (hw : ∑ i, w i = 0) (f : ι → ℝ → ℂ) (c : ℂ) (x : ℝ) :
    ∑ i, w i * (f i x - c) = ∑ i, w i * f i x := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, sub_zero]

theorem sum_decay (w : ι → ℂ) (hw : ∑ i, w i = 0) (f : ι → ℝ → ℂ) (c : ℂ) (b : ℝ)
    (h : ∀ i, (fun x => f i x - c) =O[atTop] (fun x : ℝ => x^b)) :
    (fun x => ∑ i, w i * f i x) =O[atTop] (fun x : ℝ => x^b) := by
  have hd := IsBigO.sum (s := Finset.univ)
    (fun i _ => (h i).const_mul_left (w i))
  simpa only [Finset.sum_fn, sum_centered w hw f c] using hd

theorem sum_locallyIntegrable (w : ι → ℂ) (f : ι → ℝ → ℂ)
    (h : ∀ i, LocallyIntegrableOn (f i) (Ioi 0)) :
    LocallyIntegrableOn (fun x => ∑ i, w i * f i x) (Ioi 0) := by
  have hsum : LocallyIntegrableOn (∑ i, w i • f i) (Ioi 0) :=
    Finset.sum_induction (fun i => w i • f i) (fun g : ℝ → ℂ => LocallyIntegrableOn g (Ioi 0))
      (fun _ _ => LocallyIntegrableOn.add) (locallyIntegrableOn_const (0 : ℂ)) (fun i _ => (h i).smul (w i))
  simpa only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] using hsum

/-- Weight the normalized primal and dual Gaussian sums by the actual sign character.
Orthogonality cancels both constant terms. -/
def characterPair (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) : WeakFEPair ℂ where
  f x := ∑ C, complexSign K χ C * (classPair K C).f x
  g x := ∑ C, complexSign K χ C * (classPair K C).g x
  k := Module.finrank ℚ K
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := sum_locallyIntegrable _ _ fun C => (classPair K C).hf_int
  hg_int := sum_locallyIntegrable _ _ fun C => (classPair K C).hg_int
  hk := Nat.cast_pos.mpr Module.finrank_pos
  hε := one_ne_zero
  h_feq x hx := by
    simp only [one_mul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    rw [(classPair K C).h_feq x hx]
    change _ * ((1 * (↑(x ^ (Module.finrank ℚ K : ℝ)) : ℂ)) * _) = _
    ring
  hf_top b := by
    simpa only [sub_zero] using sum_decay (complexSign K χ) (sign_orthogonality K χ hχ)
      (fun C => (classPair K C).f) (regulator K) b (fun C => by
        simpa only [classPair, (normalizedPair_constants (FractionalIdeal.mk0 K (classIdeal K C))).1] using (classPair K C).hf_top b)
  hg_top b := by
    simpa only [sub_zero] using sum_decay (complexSign K χ) (sign_orthogonality K χ hχ)
      (fun C => (classPair K C).g) (regulator K) b (fun C => by
        simpa only [classPair, (normalizedPair_constants (FractionalIdeal.mk0 K (classIdeal K C))).2] using (classPair K C).hg_top b)

theorem characterPair_strong (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) :
    IsStrongFEPair (characterPair K χ hχ) := ⟨rfl, rfl⟩

theorem characterPair_entire (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) :
    Differentiable ℂ (characterPair K χ hχ).Λ :=
  (characterPair_strong K χ hχ).differentiable_Λ

theorem characterPair_reflection (χ : ClassGroup O →* ℤˣ) (hχ : χ ≠ 1) (s : ℂ) :
    (characterPair K χ hχ).Λ ((Module.finrank ℚ K : ℂ) - s) =
      (characterPair K χ hχ).symm.Λ s := by
  simpa only [characterPair, one_smul, Complex.ofReal_natCast] using
    (characterPair K χ hχ).functional_equation s

end Proofs.Beal.ElevenWeilCharacterPair
