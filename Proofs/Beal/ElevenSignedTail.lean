module

public import Proofs.Beal.ElevenSplitPrimeProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! # The prime-power tail for an actual class character

The head cutoff tests the base prime norm. The support cutoff tests each prime
power. Disjoint subsets of the tail may use character-specific lower bounds,
with the other terms bounded individually in absolute value.
-/

@[expose] public section

namespace Proofs.Beal.ElevenSignedTail

open NumberField IsDedekindDomain Finset ElevenWeilInterface ElevenClassCharacterTest
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

/-- A prime and its exponent, indexing a summand of the explicit formula. -/
abbrev PrimePower (L : Type*) [Field L] [NumberField L] :=
  Σ _ : HeightOneSpectrum (𝓞 L), ℕ

variable (L) in
/-- All pairs in the tail, including higher powers of a prime in a split fiber. -/
noncomputable def tailPowers (X Y : ℕ) : Finset (PrimePower L) :=
  ((primesUpTo L X).filter fun v => ¬primeNorm v ≤ Y).sigma fun v => exponents X (primeNorm v)

@[simp] theorem mem_tailPowers {X Y : ℕ} {a : PrimePower L} :
    a ∈ tailPowers L X Y ↔ primeNorm a.1 ≤ X ∧ Y < primeNorm a.1 ∧ a.2 ∈ exponents X (primeNorm a.1) := by
  simp only [tailPowers, mem_sigma, mem_filter, mem_primesUpTo, not_le, and_assoc]

/-- One signed term, with the character raised to the indicated exponent. -/
noncomputable def contribution (w : ℕ → ℕ → ℝ) (χ : ClassGroup (𝓞 L) →* ℤˣ)
    (a : PrimePower L) : ℝ :=
  w (primeNorm a.1) a.2 * signVal (χ (primeClass a.1) ^ a.2)

/-- The actual signed contribution of primes above the cutoff. -/
noncomputable def signedTail (X : ℕ) (w : ℕ → ℕ → ℝ) (Y : ℕ)
    (χ : ClassGroup (𝓞 L) →* ℤˣ) : ℝ :=
  ∑ a ∈ tailPowers L X Y, contribution w χ a

/-- Triviality on the small prime classes determines the full head, including powers above Y. -/
theorem signedSum_eq_head_add_tail (X : ℕ) (w : ℕ → ℕ → ℝ) (Y : ℕ)
    (χ : ClassGroup (𝓞 L) →* ℤˣ) (hχ : ∀ v, primeNorm v ≤ Y → χ (primeClass v) = 1) :
    signedSum L X w (fun v => χ (primeClass v)) = headSum L X w Y + signedTail X w Y χ := by
  rw [signedSum_split X w _ Y, headSum, signedTail, tailPowers, Finset.sum_sigma]
  congr 1
  exact Finset.sum_congr rfl fun v hv => by rw [hχ v (mem_filter.mp hv).2, primeTerm_one]

/-- Lower bounds for the head and upper bounds for the signed loss imply the actual character gap. -/
theorem characterGap_of_certificate {X Y D : ℕ} {w : ℕ → ℕ → ℝ} {A H T : ℝ}
    (hD : (discr L).natAbs ≤ D) (hhead : H ≤ headSum L X w Y)
    (htail : ∀ χ : ClassGroup (𝓞 L) →* ℤˣ, χ ≠ 1 →
      (∀ v, primeNorm v ≤ Y → χ (primeClass v) = 1) → -signedTail X w Y χ ≤ T)
    (hmargin : Real.log D < A + H - T) : ElevenSplitPrimeSigns.CharacterGap L X w A Y := by
  intro χ hn hχ
  rw [signedSum_eq_head_add_tail X w Y χ hχ]
  linarith [log_abs_discr_le hD, htail χ hn hχ]

/-- Apply one lower bound per disjoint certified block, and absolute weights to every unlisted
prime power. The union need only be contained in the tail. -/
theorem signedLoss_le_of_blocks {ι : Type*} (X Y : ℕ) (w : ℕ → ℕ → ℝ)
    (χ : ClassGroup (𝓞 L) →* ℤˣ) (s : Finset ι) (blocks : ι → Finset (PrimePower L))
    (disj : (s : Set ι).PairwiseDisjoint blocks) (inside : ∀ i ∈ s, blocks i ⊆ tailPowers L X Y)
    (cost : ι → ℝ) (rest : ℝ)
    (hb : ∀ i ∈ s, -cost i ≤ ∑ a ∈ blocks i, contribution w χ a)
    (hr : ∑ a ∈ tailPowers L X Y \ s.biUnion blocks, |w (primeNorm a.1) a.2| ≤ rest) :
    -signedTail X w Y χ ≤ (∑ i ∈ s, cost i) + rest := by
  have sub : s.biUnion blocks ⊆ tailPowers L X Y := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
    exact inside i hi ha
  have hblocks := Finset.sum_le_sum hb
  rw [Finset.sum_neg_distrib, ← Finset.sum_biUnion disj] at hblocks
  have hrest := Finset.sum_le_sum (s := tailPowers L X Y \ s.biUnion blocks)
    (f := fun a => -|w (primeNorm a.1) a.2|) (g := contribution w χ) fun a _ => by
      rcases signVal_eq_one_or (χ (primeClass a.1) ^ a.2) with h | h <;> rw [contribution, h]
      · simpa using neg_abs_le (w (primeNorm a.1) a.2)
      · simpa using neg_le_neg (le_abs_self (w (primeNorm a.1) a.2))
  rw [Finset.sum_neg_distrib] at hrest
  have hparts := Finset.sum_sdiff (f := contribution w χ) sub
  unfold signedTail
  linarith

/-- The first-power entries of a quintuple, leaving its higher powers in the complement. -/
noncomputable def firstPowers (v : Fin 5 → HeightOneSpectrum (𝓞 L)) : Finset (PrimePower L) :=
  univ.image fun i => ⟨v i, 1⟩

theorem firstPowers_subset {X Y : ℕ} (v : Fin 5 → HeightOneSpectrum (𝓞 L))
    (h : ∀ i, Y < primeNorm (v i) ∧ primeNorm (v i) ≤ X) :
    firstPowers v ⊆ tailPowers L X Y := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  apply mem_tailPowers.mpr
  exact ⟨(h i).2, (h i).1, (mem_exponents_of_two_le (two_le_primeNorm _)).mpr
    ⟨le_rfl, by simpa using (h i).2⟩⟩

/-- The block estimate for an actual quintuple of primes over the same real-field prime. -/
theorem firstPowers_lower_bound (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ)
    (Q : HeightOneSpectrum (𝓞 ElevenRealField))
    (v : Fin 5 → HeightOneSpectrum (𝓞 ElevenSelmerField)) (hv : Function.Injective v)
    (ho : ∀ i, (v i).asIdeal.LiesOver Q.asIdeal) (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w Q.asIdeal.absNorm 1) :
    -(3 * w Q.asIdeal.absNorm 1) ≤ ∑ a ∈ firstPowers v, contribution w χ a := by
  rw [firstPowers, Finset.sum_image (fun i _ j _ h => hv (congrArg Sigma.fst h))]
  simpa only [contribution, neg_mul] using ElevenSplitPrimeProduct.first_power_lower_bound χ Q v hv ho w hw

end Proofs.Beal.ElevenSignedTail
