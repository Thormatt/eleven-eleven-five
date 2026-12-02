module

public import Proofs.Beal.ElevenWeilTailCounts
public import Proofs.Beal.ElevenSplitTags
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Periodic interval bounds for degree-one first powers

The Python wheel counts the integers in (a,b], checking residues 1 through M in each
period. Its signed cost 15 bounds the loss from complete split quintuples. The
corresponding unsigned cardinality bound is 25.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilTailWheel

open Finset
open scoped BigOperators

/-- Total cost at the first `k` positive integers in a period. -/
def initial (M : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ r ∈ range k, c ((r + 1) % M)

/-- Full periods plus the last incomplete period. Each sum has at most `M` terms. -/
def wheelPrefix (M : ℕ) (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  n / M * initial M c M + initial M c (n % M)

private theorem initial_add (M : ℕ) (c : ℕ → ℕ) (k s : ℕ) :
    initial M c (k*M+s) = initial M c (k*M) + initial M c s := by
  unfold initial
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc, Nat.mul_add_mod']

/-- The quotient-remainder prefix equals the direct inclusive enumeration. -/
theorem wheelPrefix_eq (M : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    wheelPrefix M c n = initial M c n := by
  have blocks (k : ℕ) : initial M c (k*M) = k * initial M c M := by
    induction k with
    | zero => simp [initial]
    | succ k ih => rw [Nat.succ_mul, initial_add, ih, Nat.succ_mul]
  calc
    _ = initial M c (n/M*M + n%M) := by rw [initial_add, blocks]; rfl
    _ = _ := by rw [Nat.div_add_mod']

/-- Exact wheel count in (a,b], including bins meeting or crossing a period boundary. -/
theorem wheel_interval (M : ℕ) (c : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, c (n%M) = wheelPrefix M c b - wheelPrefix M c a := by
  have h : initial M c a + ∑ n ∈ Ioc a b, c (n%M) = initial M c b := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hab, Finset.sum_insert (by simp),
        show initial M c (b+1) = initial M c b + c ((b+1)%M) by simp [initial, Finset.sum_range_succ]]
      omega
  rw [wheelPrefix_eq, wheelPrefix_eq]
  omega

/-- The modulus and the two multiplicities from the archive wheel. -/
def wheelModulus : ℕ := 30030

def degreeOneCost (signed : Bool) (r : ℕ) : ℕ :=
  if r.Coprime wheelModulus ∧ (r%11 = 1 ∨ r%11 = 10) then
    if r%5 = 1 then (if signed then 15 else 25) else 5
  else 0

private theorem coprime_wheel {p : ℕ} (hp : p.Prime) (h13 : 13 < p) : p.Coprime wheelModulus := by
  have hsmall (k : ℕ) (hk : 0 < k) (h : k ≤ 13) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr fun hd => (not_le.mpr (lt_of_le_of_lt h h13)) (Nat.le_of_dvd hk hd)
  change p.Coprime (2*3*5*7*11*13)
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨⟨hsmall 2 (by decide) (by decide), hsmall 3 (by decide) (by decide)⟩,
      hsmall 5 (by decide) (by decide)⟩, hsmall 7 (by decide) (by decide)⟩,
      hsmall 11 (by decide) (by decide)⟩, hsmall 13 (by decide) (by decide)⟩

/-- On rational primes beyond the wheel divisors, only the mod-11 and mod-5
arithmetic cases remain. The signed cost allows up to five occupied quintuples. -/
theorem degreeOneCost_prime (signed : Bool) {p : ℕ} (hp : p.Prime) (h13 : 13 < p) :
    degreeOneCost signed (p%wheelModulus) =
      (if p%11 = 1 ∨ p%11 = 10 then
        (if p%5 = 1 then (if signed then 15 else 25) else 5) else 0) := by
  have hcop := coprime_wheel hp h13
  have hrem : (p%wheelModulus).Coprime wheelModulus := by
    change Nat.gcd (p%wheelModulus) wheelModulus = 1
    rw [← Nat.gcd_rec]
    exact hcop.symm
  simp only [degreeOneCost,
    Nat.mod_mod_of_dvd p (by decide : 11 ∣ wheelModulus),
    Nat.mod_mod_of_dvd p (by decide : 5 ∣ wheelModulus)]
  by_cases hr : p%11 = 1 ∨ p%11 = 10
  · rw [ite_eq_left (And.intro hrem hr), ite_eq_left hr]
  · rw [ite_eq_right (fun h => hr h.2), ite_eq_right hr]

/-- A cardinal budget per norm controls the number of terms in the interval. -/
theorem card_le_wheel {α : Type*} (t : Finset α) (q : α → ℕ) {a b M : ℕ} (hab : a ≤ b)
    (c : ℕ → ℕ) (hbin : ∀ x ∈ t, q x ∈ Ioc a b)
    (hf : ∀ n ∈ Ioc a b, (t.filter fun x => q x = n).card ≤ c (n%M)) :
    t.card ≤ wheelPrefix M c b - wheelPrefix M c a := by
  rw [card_eq_sum_card_fiberwise hbin, ← wheel_interval M c hab]
  exact sum_le_sum hf

/-- A signed loss budget per norm controls the total loss. In a split residue this
applies to the signed loss of entire quintuples, even if there are 25 terms. -/
theorem sum_le_wheel {α : Type*} (t : Finset α) (q : α → ℕ) {a b M : ℕ} (hab : a ≤ b)
    (c : ℕ → ℕ) (loss : α → ℝ) (W : ℝ) (hbin : ∀ x ∈ t, q x ∈ Ioc a b)
    (hf : ∀ n ∈ Ioc a b, ∑ x ∈ t.filter (fun x => q x = n), loss x ≤ (c (n%M) : ℝ)*W) :
    ∑ x ∈ t, loss x ≤ ((wheelPrefix M c b - wheelPrefix M c a : ℕ) : ℝ)*W := by
  rw [← wheel_interval M c hab, Nat.cast_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to hbin]
  exact sum_le_sum hf

open NumberField ElevenSignedTail ElevenWeilInterface
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

/-- Only first powers of prime norm in the bin. Prime norms that are proper powers of
rational primes are accounted for in the complementary tail. -/
noncomputable def firstPowerBin (t : Finset (PrimePower L)) (a b : ℕ) : Finset (PrimePower L) :=
  t.filter fun z => (primeNorm z.1).Prime ∧ z.2 = 1 ∧ primeNorm z.1 ∈ Ioc a b

/-- Bound B91's actual signed loss on the degree-one first-power part of the bin.
The per-norm premise may be discharged with the complete split-block bound. -/
theorem firstPowerBin_loss_le (t : Finset (PrimePower L)) {a b : ℕ} (hab : a ≤ b)
    (w : ℕ → ℕ → ℝ) (χ : ClassGroup (𝓞 L) →* ℤˣ) (W : ℝ)
    (hf : ∀ n ∈ Ioc a b, -(∑ z ∈ (firstPowerBin t a b).filter (fun z => primeNorm z.1 = n),
        contribution w χ z) ≤ (degreeOneCost true (n%wheelModulus) : ℝ)*W) :
    -(∑ z ∈ firstPowerBin t a b, contribution w χ z) ≤
      ((wheelPrefix wheelModulus (degreeOneCost true) b -
        wheelPrefix wheelModulus (degreeOneCost true) a : ℕ) : ℝ)*W := by
  simpa only [sum_neg_distrib] using
    sum_le_wheel (firstPowerBin t a b) (fun z => primeNorm z.1) hab (degreeOneCost true)
      (fun z => -contribution w χ z) W (fun z hz => (mem_filter.mp hz).2.2.2)
      (fun n hn => by simpa only [sum_neg_distrib] using hf n hn)

/-- A composite index has an empty degree-one fiber, including prime powers p^f with f ≥ 2. -/
theorem firstPowerBin_fiber_eq_empty (t : Finset (PrimePower L)) (a b : ℕ) {n : ℕ}
    (hn : ¬ n.Prime) :
    (firstPowerBin t a b).filter (fun z => primeNorm z.1 = n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨hz, hq⟩ := mem_filter.mp hz
  exact hn (hq ▸ (mem_filter.mp hz).2.1)

/-- Combine the signed wheel bin with a separately certified loss for every other
tail term. In particular the complement retains the higher residue degree first powers. -/
theorem signedTail_loss_le_wheel {X Y a b : ℕ} (hab : a ≤ b) (w : ℕ → ℕ → ℝ)
    (χ : ClassGroup (𝓞 L) →* ℤˣ) (W rest : ℝ) (hW : 0 ≤ W)
    (hf : ∀ n ∈ Ioc a b, n.Prime → -(∑ z ∈ (firstPowerBin (tailPowers L X Y) a b).filter
        (fun z => primeNorm z.1 = n), contribution w χ z) ≤
        (degreeOneCost true (n%wheelModulus) : ℝ)*W)
    (hrest : -(∑ z ∈ tailPowers L X Y \ firstPowerBin (tailPowers L X Y) a b,
        contribution w χ z) ≤ rest) :
    -signedTail X w Y χ ≤ ((wheelPrefix wheelModulus (degreeOneCost true) b -
      wheelPrefix wheelModulus (degreeOneCost true) a : ℕ) : ℝ)*W + rest := by
  have hsub : firstPowerBin (tailPowers L X Y) a b ⊆ tailPowers L X Y := filter_subset _ _
  have hparts := sum_sdiff (f := contribution w χ) hsub
  have hbin := firstPowerBin_loss_le (tailPowers L X Y) hab w χ W fun n hn => by
    by_cases hp : n.Prime
    · exact hf n hn hp
    · rw [firstPowerBin_fiber_eq_empty _ _ _ hp, sum_empty, neg_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hW
  unfold signedTail
  linarith

private theorem firstPowerBin_fiber {a b p X Y : ℕ} (hp : p.Prime) (hy : Y < p)
    (hbin : p ∈ Ioc a b) :
    (firstPowerBin (tailPowers L X Y) a b).filter (fun z => primeNorm z.1 = p) =
      ((primesUpTo L X).filter (fun v => primeNorm v = p)).image
        (fun v => (⟨v, 1⟩ : PrimePower L)) := by
  ext z
  obtain ⟨v,j⟩ := z
  constructor
  · intro hz
    obtain ⟨hz, hq⟩ := mem_filter.mp hz
    obtain ⟨ht, _, hj, _⟩ := mem_filter.mp hz
    change j = 1 at hj
    subst j
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_primesUpTo.mpr (mem_tailPowers.mp ht).1, hq⟩, rfl⟩
  · intro hz
    obtain ⟨u, hu, h⟩ := mem_image.mp hz
    cases h
    obtain ⟨hx,hq⟩ := mem_filter.mp hu
    have hx' := mem_primesUpTo.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_tailPowers.mpr ⟨hx', hq ▸ hy, ?_⟩,
      hq ▸ hp, rfl, hq ▸ hbin⟩, hq⟩
    exact (mem_exponents_of_two_le (two_le_primeNorm _)).mpr ⟨le_rfl, by simpa using hx'⟩

open ElevenWeilTailCounts ElevenRootCount ElevenClassCharacterTest

/-- Actual far-bin signed bound. Beyond 13 the arithmetic bounds (0, 5, 15) follow from
the cyclotomic degree constraint, the root count, and the signed complete-fiber theorem.
Only a scalar weight enclosure and the exact complementary tail budget are inputs. -/
theorem eleven_signedTail_loss_le_wheel {X Y a b : ℕ} (hab : a ≤ b) (h13 : 13 ≤ a)
    (hY : Y ≤ a) (w : ℕ → ℕ → ℝ) (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ)
    (W rest : ℝ) (hW : 0 ≤ W) (hw : ∀ p ∈ Ioc a b, p.Prime → 0 ≤ w p 1 ∧ w p 1 ≤ W)
    (hrest : -(∑ z ∈ tailPowers ElevenSelmerField X Y \ firstPowerBin
        (tailPowers ElevenSelmerField X Y) a b, contribution w χ z) ≤ rest) :
    -signedTail X w Y χ ≤ ((wheelPrefix wheelModulus (degreeOneCost true) b -
      wheelPrefix wheelModulus (degreeOneCost true) a : ℕ) : ℝ)*W + rest := by
  apply signedTail_loss_le_wheel hab w χ W rest hW _ hrest
  intro p hbin hp
  have hp13 : 13 < p := h13.trans_lt (mem_Ioc.mp hbin).1
  have : Fact p.Prime := ⟨hp⟩
  have hgood : (14080 : ZMod p) ≠ 0 := by
    apply ElevenHeadSum.good_of_not_dvd
    intro h
    exact hp.coprime_iff_not_dvd.mp (coprime_wheel hp hp13)
      (hp.dvd_of_dvd_pow (h.trans (by decide : 14080 ∣ wheelModulus^8)))
  let t := (primesUpTo ElevenSelmerField X).filter (fun v => primeNorm v = p)
  have ht (v) (hv : v ∈ t) : primeNorm v = p := (mem_filter.mp hv).2
  rw [firstPowerBin_fiber hp (hY.trans_lt (mem_Ioc.mp hbin).1) hbin,
    sum_image (fun i _ j _ h => congrArg Sigma.fst h), degreeOneCost_prime _ hp hp13]
  simp only [contribution, pow_one]
  obtain ⟨hw0, hwW⟩ := hw p hbin hp
  by_cases hr : p%11 = 1 ∨ p%11 = 10
  · rw [ite_eq_left hr]
    by_cases h5 : p%5 = 1
    · rw [ite_eq_left h5]
      have h := ElevenSplitTags.sum_norm_lower_bound_fifteen hgood h5 χ w hw0 X
      norm_num
      linarith
    · rw [ite_eq_right h5]
      have hc := ElevenSplitTags.atMostPrimes_five hgood h5 t ht
      have hs := sum_le_sum (s := t) (f := fun v => -(w (primeNorm v) 1 * signVal (χ (primeClass v))))
        (g := fun _ => W) fun v hv => by
          rw [ht v hv]
          rcases signVal_eq_one_or (χ (primeClass v)) with h | h <;> rw [h] <;> linarith
      rw [sum_neg_distrib, sum_const, nsmul_eq_mul] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hW)
  · rw [ite_eq_right hr]
    have hc := atMostPrimes_zero_of_residue hp (by omega) (fun h => hr (.inl h)) (fun h => hr (.inr h)) t ht
    have he : t = ∅ := card_eq_zero.mp (Nat.le_zero.mp hc)
    change -(∑ v ∈ t, _) ≤ _
    rw [he, sum_empty, neg_zero]
    simp

end Proofs.Beal.ElevenWeilTailWheel
