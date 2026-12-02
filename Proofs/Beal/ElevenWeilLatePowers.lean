module

public import Proofs.Beal.ElevenWeilTailCounts
public import Proofs.Beal.ElevenHeadBins

/-! # The late tail from composite prime-ideal norms in degree 25 -/

@[expose] public section

namespace Proofs.Beal.ElevenWeilLatePowers

open NumberField IsDedekindDomain Finset ElevenSignedTail ElevenWeilInterface ElevenRootCount
open ElevenWeilTailCounts ElevenWeilPrimeWeight ElevenWeilWeightBounds ElevenWeilAutocorrelation
open ElevenHeadBins (scalarWeight_natCast_nonneg)
open scoped Classical NumberField

/-- The possible prime bases of the f-th powers lie in (lo, hi]. -/
structure RootBand where
  f : ℕ
  lo : ℕ
  hi : ℕ
deriving DecidableEq

/-- An interval of norms (lo, hi] and an upper bound on the weight at lo. -/
structure Bin where
  lo : ℕ
  hi : ℕ
  rows : List RootBand
  upper : ℚ
deriving DecidableEq

def Bin.count (b : Bin) : ℕ := (b.rows.map fun r => (r.hi-r.lo)*(25/r.f)).sum

def Bin.cost (b : Bin) : ℚ := b.count * b.upper

def Bin.checked (b : Bin) : Bool :=
  (List.range 24).all fun i => b.rows.any fun r =>
    decide (r.f = i+2 ∧ r.lo ^ r.f ≤ b.lo ∧ b.hi < (r.hi+1) ^ r.f)

/-- Check consecutive endpoints and a root enclosure for every possible composite degree. -/
def checkBins : ℕ → ℕ → List Bin → Bool
  | A, X, [] => A == X
  | A, X, b :: bs => decide (b.lo = A ∧ b.lo ≤ b.hi) && b.checked && checkBins b.hi X bs

local notation "PP" => PrimePower ElevenSelmerField

private noncomputable def rowSet (t : Finset PP) (r : RootBand) : Finset PP :=
  (Ioc r.lo r.hi).biUnion fun p =>
    if p.Prime ∧ 0 < r.f then fiber t (p^r.f,1) else ∅

private theorem rowSet_card (t : Finset PP) (r : RootBand) :
    (rowSet t r).card ≤ (r.hi-r.lo)*(25/r.f) := by
  unfold rowSet
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ Ioc r.lo r.hi, 25/r.f := by
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with h
      · exact fiber_card_le _ (eleven_atMostPrimes_prime_pow h.1 h.2)
      · simp
    _ = _ := by simp [Nat.card_Ioc]

private theorem count_cover {t : Finset PP} (rows : List RootBand)
    (hc : ∀ a ∈ t, ∃ r ∈ rows, a ∈ rowSet t r) :
    t.card ≤ (rows.map fun r => (r.hi-r.lo)*(25/r.f)).sum := by
  let union (rs : List RootBand) := (rs.map (rowSet t)).foldr (· ∪ ·) ∅
  have hm {a : PP} {r : RootBand} (rs : List RootBand) (hr : r ∈ rs)
      (ha : a ∈ rowSet t r) : a ∈ union rs := by
    induction rs with
    | nil => simp at hr
    | cons hd tl ih =>
      rcases List.mem_cons.mp hr with e | h
      · subst r; exact mem_union_left _ ha
      · exact mem_union_right _ (ih h)
  have hu (rs : List RootBand) : (union rs).card ≤
      (rs.map fun r => (r.hi-r.lo)*(25/r.f)).sum := by
    induction rs with
    | nil => simp [union]
    | cons r rs ih =>
      exact (card_union_le (rowSet t r) (union rs)).trans (Nat.add_le_add (rowSet_card t r) ih)
  apply (card_le_card (t := union rows) _).trans (hu rows)
  intro a ha
  obtain ⟨r,hr,har⟩ := hc a ha
  exact hm rows hr har

private theorem bin_count (b : Bin) (hb : b.checked = true) (t : Finset PP)
    (ht : ∀ a ∈ t, b.lo < primeNorm a.1 ∧ primeNorm a.1 ≤ b.hi ∧ a.2 = 1 ∧
      ¬ (primeNorm a.1).Prime) : t.card ≤ b.count := by
  apply count_cover
  intro a ha
  obtain ⟨hlo,hhi,hj,hn⟩ := ht a ha
  obtain ⟨p,f,hp,hf,hq⟩ := (isPrimePow_nat_iff _).mp (isPrimePow_primeNorm a.1)
  have hf2 : 2 ≤ f := by
    by_contra! hh
    have : f = 1 := by omega
    rw [this, pow_one] at hq
    exact hn (hq ▸ hp)
  have hf25 : f ≤ 25 := by
    have hh := eleven_atMostPrimes_prime_pow hp hf {a.1} (by simpa using hq.symm)
    rw [card_singleton] at hh
    by_contra! h
    rw [Nat.div_eq_of_lt h] at hh
    omega
  have hi : f-2 ∈ List.range 24 := List.mem_range.mpr (by omega)
  obtain ⟨r,hr,hcheck⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb (f-2) hi)
  obtain ⟨hef,hl,hu⟩ := of_decide_eq_true hcheck
  have he : r.f = f := by omega
  rw [he] at hl hu
  have low : r.lo < p := by
    by_contra! h
    have := Nat.pow_le_pow_left h f
    omega
  have high : p ≤ r.hi := by
    by_contra! h
    have hpow : (r.hi + 1)^f ≤ p^f := Nat.pow_le_pow_left h f
    rw [hq] at hpow
    exact hu.not_ge (hpow.trans hhi)
  refine ⟨r,hr,mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨low,high⟩,?_⟩⟩
  rw [ite_eq_left ⟨hp, he ▸ hf⟩]
  exact mem_filter.mpr ⟨ha, Prod.ext (by simpa [normExponent,he] using hq.symm) hj⟩

private theorem bin_bound (b : Bin) (h4 : 4 ≤ b.lo) (hb : b.checked = true)
    (hw : scalarWeight (b.lo : ℝ) ≤ (b.upper : ℝ)) (t : Finset PP)
    (ht : ∀ a ∈ t, b.lo < primeNorm a.1 ∧ primeNorm a.1 ≤ b.hi ∧ a.2 = 1 ∧
      ¬ (primeNorm a.1).Prime) :
    ∑ a ∈ t, |primeWeight b15Width (primeNorm a.1) a.2| ≤ (b.cost : ℝ) := by
  have hnn := (scalarWeight_natCast_nonneg b.lo).trans hw
  calc
    _ ≤ ∑ _a ∈ t, (b.upper : ℝ) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hl,_,hj,_⟩ := ht a ha
      rw [hj, primeWeight_eq_scalar_div (by decide : 0 < 1)]
      simp only [pow_one, Nat.cast_one, div_one, abs_of_nonneg (scalarWeight_natCast_nonneg _)]
      have h4' : (4:ℝ) ≤ b.lo := by exact_mod_cast h4
      have hle : (b.lo:ℝ) ≤ primeNorm a.1 := by exact_mod_cast hl.le
      exact (scalarWeight_antitoneOn h4' (h4'.trans hle) hle).trans hw
    _ = (t.card:ℝ) * b.upper := by simp
    _ ≤ _ := by
      unfold Bin.cost
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bin_count b hb t ht) hnn

private theorem bins_bound {A X : ℕ} {bins : List Bin} (h4 : 4 ≤ A)
    (hc : checkBins A X bins = true)
    (hw : ∀ b ∈ bins, scalarWeight (b.lo : ℝ) ≤ (b.upper : ℝ)) (t : Finset PP)
    (ht : ∀ a ∈ t, A < primeNorm a.1 ∧ primeNorm a.1 ≤ X ∧ a.2 = 1 ∧
      ¬ (primeNorm a.1).Prime) :
    ∑ a ∈ t, |primeWeight b15Width (primeNorm a.1) a.2| ≤ (((bins.map Bin.cost).sum : ℚ) : ℝ) := by
  induction bins generalizing A t with
  | nil =>
    have hAX : A = X := by simpa [checkBins] using hc
    have hem : t = ∅ := eq_empty_of_forall_notMem fun a ha =>
      (ht a ha).1.not_ge (hAX ▸ (ht a ha).2.1)
    simp [hem]
  | cons b bs ih =>
    obtain ⟨⟨⟨hlo,hhi⟩,hchecked⟩,htail⟩ :
        ((b.lo = A ∧ b.lo ≤ b.hi) ∧ b.checked = true) ∧ checkBins b.hi X bs = true := by
      simpa only [checkBins, Bool.and_eq_true, decide_eq_true_eq] using hc
    subst A
    let pred (a : PP) := primeNorm a.1 ≤ b.hi
    have h₁ := bin_bound b h4 hchecked (hw b (by simp)) (t.filter pred) (by
      intro a ha
      obtain ⟨ha,hle⟩ := mem_filter.mp ha
      exact ⟨(ht a ha).1, hle, (ht a ha).2.2⟩)
    have h₂ := ih (h4.trans hhi) htail (fun c hc => hw c (by simp [hc]))
      (t.filter fun a => ¬pred a) (by
        intro a ha
        obtain ⟨ha,hn⟩ := mem_filter.mp ha
        exact ⟨lt_of_not_ge hn, (ht a ha).2⟩)
    rw [← sum_filter_add_sum_filter_not t pred]
    simpa only [List.map_cons, List.sum_cons, Rat.cast_add] using add_le_add h₁ h₂

/-- Absolute-weight bound for any subset of the late composite-norm tail. -/
theorem sum_abs_le {A X : ℕ} {bins : List Bin} (h4 : 4 ≤ A) (hsq : X < A^2)
    (hc : checkBins A X bins = true)
    (hw : ∀ b ∈ bins, scalarWeight (b.lo : ℝ) ≤ (b.upper : ℝ)) (t : Finset PP)
    (ht : t ⊆ tailPowers ElevenSelmerField X A) (hn : ∀ a ∈ t, ¬(primeNorm a.1).Prime) :
    ∑ a ∈ t, |primeWeight b15Width (primeNorm a.1) a.2| ≤ (((bins.map Bin.cost).sum : ℚ) : ℝ) := by
  apply bins_bound h4 hc hw t
  intro a ha
  obtain ⟨hqX,hAq,hj⟩ := mem_tailPowers.mp (ht ha)
  obtain ⟨hj1,hpow⟩ := (mem_exponents_of_two_le (two_le_primeNorm _)).mp hj
  refine ⟨hAq,hqX,?_,hn a ha⟩
  by_contra! h
  have hj2 : 2 ≤ a.2 := by omega
  have hsq' := Nat.pow_le_pow_left hAq.le 2
  have hlarge := Nat.pow_le_pow_right (by have := two_le_primeNorm a.1; omega : 0 < primeNorm a.1) hj2
  omega

/-- The same cost bounds the loss for any sign character. -/
theorem signed_loss_le {A X : ℕ} {bins : List Bin} (h4 : 4 ≤ A) (hsq : X < A^2)
    (hc : checkBins A X bins = true)
    (hw : ∀ b ∈ bins, scalarWeight (b.lo : ℝ) ≤ (b.upper : ℝ)) (t : Finset PP)
    (ht : t ⊆ tailPowers ElevenSelmerField X A) (hn : ∀ a ∈ t, ¬(primeNorm a.1).Prime)
    (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) :
    -(∑ a ∈ t, contribution (primeWeight b15Width) χ a) ≤ (((bins.map Bin.cost).sum : ℚ) : ℝ) := by
  rw [← sum_neg_distrib]
  apply le_trans (sum_le_sum ?_) (sum_abs_le h4 hsq hc hw t ht hn)
  intro a _
  rcases signVal_eq_one_or (χ (ElevenClassCharacterTest.primeClass a.1) ^ a.2) with h | h
  · simpa [contribution,h] using neg_le_abs (primeWeight b15Width (primeNorm a.1) a.2)
  · simpa [contribution,h] using le_abs_self (primeWeight b15Width (primeNorm a.1) a.2)

end Proofs.Beal.ElevenWeilLatePowers
