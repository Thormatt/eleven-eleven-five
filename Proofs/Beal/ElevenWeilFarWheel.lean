module

public import Proofs.Beal.ElevenWeilTailWheel

/-! # The signed wheel over a partition of the far tail

Consecutive bins represent (left,right]. Numeric charges require two prefix values
per bin. When X<A² the only remaining terms have nonprime base norm.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilFarWheel

open Finset NumberField ElevenWeilInterface ElevenSignedTail ElevenWeilTailWheel
open scoped Classical

structure Bin where
  hi : ℕ
  upper : ℚ
  deriving DecidableEq, Repr

/-- Last right endpoint, defaulting to the start for an empty partition. -/
def lastHi (a : ℕ) : List Bin → ℕ
  | [] => a
  | b :: bs => lastHi b.hi bs

/-- Computable rational cost of the consecutive bins. -/
def costAux (a : ℕ) (g : ℕ → ℕ) : List Bin → ℚ
  | [] => 0
  | b :: bs => (g b.hi - g a : ℕ) * (b.upper : ℚ) + costAux b.hi g bs

/-- Every rational prime in each bin obeys that bin's certified weight enclosure. -/
def Valid (w : ℕ → ℕ → ℝ) (a : ℕ) : List Bin → Prop
  | [] => True
  | b :: bs => a ≤ b.hi ∧ 0 ≤ b.upper ∧
      (∀ p ∈ Ioc a b.hi, p.Prime → 0 ≤ w p 1 ∧ w p 1 ≤ (b.upper : ℝ)) ∧ Valid w b.hi bs

private theorem le_lastHi {w a bs} (h : Valid w a bs) : a ≤ lastHi a bs := by
  induction bs generalizing a with
  | nil => exact le_rfl
  | cons b bs ih => exact h.1.trans (ih h.2.2.2)

private theorem bin_split (t : Finset (PrimePower ElevenSelmerField))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    firstPowerBin t a c = firstPowerBin t a b ∪ firstPowerBin t b c := by
  ext z
  simp only [firstPowerBin, mem_union, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hz, hp, hj, ha, hc⟩
    by_cases h : primeNorm z.1 ≤ b
    · exact Or.inl ⟨hz, hp, hj, ha, h⟩
    · exact Or.inr ⟨hz, hp, hj, lt_of_not_ge h, hc⟩
  · rintro (⟨hz, hp, hj, ha, hb⟩ | ⟨hz, hp, hj, hb, hc⟩)
    · exact ⟨hz, hp, hj, ha, hb.trans hbc⟩
    · exact ⟨hz, hp, hj, hab.trans_lt hb, hc⟩

private theorem bin_disjoint (t : Finset (PrimePower ElevenSelmerField)) (a b c : ℕ) :
    Disjoint (firstPowerBin t a b) (firstPowerBin t b c) := by
  apply disjoint_left.mpr
  intro z h₁ h₂
  exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h₁).2.2.2).2)
    (mem_Ioc.mp (mem_filter.mp h₂).2.2.2).1

private theorem single_bin_loss {X A a b : ℕ} (hab : a ≤ b) (h13 : 13 ≤ a) (hA : A ≤ a)
    (w : ℕ → ℕ → ℝ) (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ)
    (W : ℝ) (hW : 0 ≤ W) (hw : ∀ p ∈ Ioc a b, p.Prime → 0 ≤ w p 1 ∧ w p 1 ≤ W) :
    -(∑ z ∈ firstPowerBin (tailPowers ElevenSelmerField X A) a b, contribution w χ z) ≤
      ((wheelPrefix wheelModulus (degreeOneCost true) b -
        wheelPrefix wheelModulus (degreeOneCost true) a : ℕ) : ℝ) * W := by
  let t := tailPowers ElevenSelmerField X A
  let s := firstPowerBin t a b
  have hsub : s ⊆ t := filter_subset _ _
  have hparts := sum_sdiff (f := contribution w χ) hsub
  have h := eleven_signedTail_loss_le_wheel hab h13 hA w χ W
    (-(∑ z ∈ t \ s, contribution w χ z)) hW hw le_rfl
  change -(∑ z ∈ t, contribution w χ z) ≤ _ + -(∑ z ∈ t \ s, contribution w χ z) at h
  change -(∑ z ∈ s, contribution w χ z) ≤ _
  linarith

/-- Sum the signed degree-one first powers from A through the last right endpoint.
The numerical prefix only needs to agree with the mathematical wheel at the bin endpoints. -/
theorem far_primePart_le {X A a : ℕ} (h13 : 13 ≤ a) (hA : A ≤ a) (w : ℕ → ℕ → ℝ)
    (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) (g : ℕ → ℕ) (bs : List Bin)
    (valid : Valid w a bs)
    (hpref : ∀ n ∈ a :: bs.map Bin.hi, g n = wheelPrefix wheelModulus (degreeOneCost true) n) :
    -(∑ z ∈ firstPowerBin (tailPowers ElevenSelmerField X A) a (lastHi a bs),
      contribution w χ z) ≤ (costAux a g bs : ℝ) := by
  let t := tailPowers ElevenSelmerField X A
  induction bs generalizing a with
  | nil => simp [firstPowerBin, lastHi, costAux]
  | cons b bs ih =>
    obtain ⟨hab, hW, hw, hv⟩ := valid
    have pref_tail : ∀ n ∈ b.hi :: bs.map Bin.hi, g n = wheelPrefix wheelModulus (degreeOneCost true) n :=
      fun n hn => hpref n (List.mem_cons_of_mem a hn)
    have hnext := ih (h13.trans hab) (hA.trans hab) hv pref_tail
    have hcur := single_bin_loss (X := X) hab h13 hA w χ b.upper (by exact_mod_cast hW) hw
    rw [← pref_tail _ (by simp), ← hpref a (by simp)] at hcur
    change -(∑ z ∈ firstPowerBin t a (lastHi b.hi bs), contribution w χ z) ≤ _
    rw [bin_split t hab (le_lastHi hv), sum_union (bin_disjoint _ _ _ _)]
    simp only [costAux, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    linarith

/-- If X<A², every exponent in the tail above A equals one. -/
theorem far_exponent_eq_one {X A : ℕ} (hX : X < A^2)
    {z : PrimePower ElevenSelmerField} (hz : z ∈ tailPowers ElevenSelmerField X A) : z.2 = 1 := by
  obtain ⟨_, hq, hj⟩ := mem_tailPowers.mp hz
  obtain ⟨hj1, hjX⟩ := (mem_exponents_of_two_le (two_le_primeNorm _)).mp hj
  by_contra! h
  have h2 : 2 ≤ z.2 := by omega
  have hle := Nat.pow_le_pow_right (by have := two_le_primeNorm z.1; omega : 0 < primeNorm z.1) h2
  have hsq : A^2 ≤ (primeNorm z.1)^2 := Nat.pow_le_pow_left hq.le _
  omega

/-- Total signed far loss. The residual premise matches B125's theorem on arbitrary
subsets of the proper-prime-power norms. -/
theorem far_signedTail_le {X A : ℕ} (h13 : 13 ≤ A) (hX : X < A^2)
    (w : ℕ → ℕ → ℝ) (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ)
    (g : ℕ → ℕ) (bs : List Bin) (hend : lastHi A bs = X) (valid : Valid w A bs)
    (hpref : ∀ n ∈ A :: bs.map Bin.hi, g n = wheelPrefix wheelModulus (degreeOneCost true) n)
    (C : ℝ) (hcomp : ∀ t ⊆ tailPowers ElevenSelmerField X A, (∀ z ∈ t, ¬ (primeNorm z.1).Prime) →
      -(∑ z ∈ t, contribution w χ z) ≤ C) :
    -signedTail X w A χ ≤ (costAux A g bs : ℝ) + C := by
  let t := tailPowers ElevenSelmerField X A
  let s := firstPowerBin t A X
  have hsub : s ⊆ t := filter_subset _ _
  have hp := far_primePart_le (X := X) h13 le_rfl w χ g bs valid hpref
  rw [hend] at hp
  have hr := hcomp (t \ s) sdiff_subset (by
    intro z hz hprime
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hz
    obtain ⟨hX', hA', _⟩ := mem_tailPowers.mp ht
    exact hn (mem_filter.mpr ⟨ht, hprime, far_exponent_eq_one hX ht, mem_Ioc.mpr ⟨hA', hX'⟩⟩))
  have hparts := sum_sdiff (f := contribution w χ) hsub
  change -(∑ z ∈ t, contribution w χ z) ≤ _
  linarith

end Proofs.Beal.ElevenWeilFarWheel
