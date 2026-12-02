module

public import Proofs.Beal.ElevenPrimeDegreeFilter
public import Proofs.Beal.ElevenRootCount
public import Proofs.Beal.ElevenSignedTail

/-! # Counting the prime-power terms remaining in a signed tail -/

@[expose] public section

namespace Proofs.Beal.ElevenWeilTailCounts

open NumberField IsDedekindDomain Finset ElevenWeilInterface ElevenRootCount ElevenSignedTail
open scoped Classical

/-- Away from the two split residue classes modulo eleven, the residue-degree constraint
rules out all four lowest positive degrees. -/
theorem atMostPrimes_zero_of_small_degree {p f : ℕ} (hp : p.Prime) (h11 : 11 < p)
    (h1 : p % 11 ≠ 1) (h10 : p % 11 ≠ 10) (hf : 0 < f) (hf5 : f < 5) :
    AtMostPrimes ElevenSelmerField (p ^ f) 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro s hs
  rw [Nat.le_zero, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hOver, hdeg⟩ := liesOver_of_primeNorm hp hf v (hs v hv)
  have h := elevenSelmer_five_le_inertiaDeg p v.asIdeal ⟨v.isPrime, hOver⟩ h11 h1 h10
  omega

/-- Such a rational prime contributes no norm-p prime. -/
theorem atMostPrimes_zero_of_residue {p : ℕ} (hp : p.Prime) (h11 : 11 < p)
    (h1 : p % 11 ≠ 1) (h10 : p % 11 ≠ 10) :
    AtMostPrimes ElevenSelmerField p 0 := by
  simpa using atMostPrimes_zero_of_small_degree hp h11 h1 h10 (f := 1) (by decide) (by decide)

variable {L : Type*} [Field L] [NumberField L]

/-- The weight of a prime power depends on its base prime norm and its exponent. -/
noncomputable def normExponent (a : PrimePower L) : ℕ × ℕ := (primeNorm a.1, a.2)

/-- The terms in one norm and exponent group inside a given finite set. -/
noncomputable def fiber (t : Finset (PrimePower L)) (b : ℕ × ℕ) : Finset (PrimePower L) :=
  t.filter fun a => normExponent a = b

/-- For a fixed exponent each prime occurs once, so B83's count applies to any finite group. -/
theorem fiber_card_le (t : Finset (PrimePower L)) {b : ℕ × ℕ} {k : ℕ}
    (hk : AtMostPrimes L b.1 k) : (fiber t b).card ≤ k := by
  let v : PrimePower L → HeightOneSpectrum (𝓞 L) := Sigma.fst
  have hinj : Set.InjOn v (fiber t b) := by
    rintro ⟨P,i⟩ hi ⟨Q,j⟩ hj hp
    change P = Q at hp
    subst Q
    have h₁ : i = b.2 := congrArg Prod.snd (mem_filter.mp hi).2
    have h₂ : j = b.2 := congrArg Prod.snd (mem_filter.mp hj).2
    rw [h₁, h₂]
  rw [← card_image_of_injOn hinj]
  apply hk
  intro P hP
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hP
  exact congrArg Prod.fst (mem_filter.mp ha).2

/-- Partition an arbitrary finite set of prime powers into covered groups, allowing
extra numerical labels in the certificate. -/
theorem sum_abs_eq_grouped (t : Finset (PrimePower L)) (bins : Finset (ℕ × ℕ))
    (cover : ∀ a ∈ t, normExponent a ∈ bins) (w : ℕ → ℕ → ℝ) :
    ∑ a ∈ t, |w (primeNorm a.1) a.2| =
      ∑ b ∈ bins, ((fiber t b).card : ℝ) * |w b.1 b.2| := by
  simpa only [fiber, sum_const, nsmul_eq_mul, normExponent] using
    (sum_fiberwise_of_maps_to' cover (fun b => |w b.1 b.2|)).symm

/-- An upper bound on each prime count gives an undiscounted grouped absolute bound. -/
theorem sum_abs_le_of_counts (t : Finset (PrimePower L)) (bins : Finset (ℕ × ℕ))
    (cover : ∀ a ∈ t, normExponent a ∈ bins) (w : ℕ → ℕ → ℝ) (k : ℕ → ℕ)
    (hk : ∀ b ∈ bins, AtMostPrimes L b.1 (k b.1)) :
    ∑ a ∈ t, |w (primeNorm a.1) a.2| ≤ ∑ b ∈ bins, (k b.1 : ℝ) * |w b.1 b.2| := by
  rw [sum_abs_eq_grouped t bins cover]
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (fiber_card_le t (hk b hb))) (abs_nonneg _)

/-- Deletion credits in a group may be taken only from actual removed terms
with the same base norm and the same exponent. -/
theorem sdiff_fiber_card_le (t used : Finset (PrimePower L)) (hsub : used ⊆ t)
    (b : ℕ × ℕ) {k credit : ℕ} (hk : AtMostPrimes L b.1 k)
    (hcredit : credit ≤ (fiber used b).card) : (fiber (t \ used) b).card ≤ k - credit := by
  have h : fiber (t \ used) b = fiber t b \ fiber used b := by
    ext a
    simp [fiber]
    tauto
  have hsub' : fiber used b ⊆ fiber t b := filter_subset_filter _ hsub
  rw [h, card_sdiff_of_subset hsub']
  have hbound := fiber_card_le t hk
  omega

/-- Count the deleted terms of a single group block by block. The blocks are the
same pairwise disjoint sets used for the signed estimates. -/
theorem fiber_biUnion_card {ι : Type*} (s : Finset ι) (blocks : ι → Finset (PrimePower L))
    (disj : (s : Set ι).PairwiseDisjoint blocks) (b : ℕ × ℕ) :
    (fiber (s.biUnion blocks) b).card = ∑ i ∈ s, (fiber (blocks i) b).card := by
  unfold fiber
  rw [filter_biUnion]
  apply card_biUnion
  exact fun i hi j hj hij => disjoint_filter_filter (disj hi hj hij)

/-- Bound the exact complement used by B91. A per-group charge can include
an interval or rational upper bound for the absolute weight. -/
theorem rest_le_of_counts {ι : Type*} (X Y : ℕ) (s : Finset ι) (blocks : ι → Finset (PrimePower L))
    (inside : ∀ i ∈ s, blocks i ⊆ tailPowers L X Y)
    (bins : Finset (ℕ × ℕ))
    (cover : ∀ a ∈ tailPowers L X Y \ s.biUnion blocks, normExponent a ∈ bins)
    (w : ℕ → ℕ → ℝ) (k : ℕ → ℕ) (credit : ℕ × ℕ → ℕ) (charge : ℕ × ℕ → ℝ)
    (hk : ∀ b ∈ bins, AtMostPrimes L b.1 (k b.1))
    (hcredit : ∀ b ∈ bins, credit b ≤ (fiber (s.biUnion blocks) b).card)
    (hcharge : ∀ b ∈ bins, ((k b.1 - credit b : ℕ) : ℝ) * |w b.1 b.2| ≤ charge b) :
    ∑ a ∈ tailPowers L X Y \ s.biUnion blocks, |w (primeNorm a.1) a.2| ≤ ∑ b ∈ bins, charge b := by
  have hsub : s.biUnion blocks ⊆ tailPowers L X Y := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
    exact inside i hi ha
  rw [sum_abs_eq_grouped _ bins cover]
  apply sum_le_sum
  intro b hb
  have h := sdiff_fiber_card_le _ _ hsub b (hk b hb) (hcredit b hb)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)).trans (hcharge b hb)

end Proofs.Beal.ElevenWeilTailCounts
