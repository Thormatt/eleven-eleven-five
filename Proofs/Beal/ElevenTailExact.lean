module

public import Proofs.Beal.ElevenWeilTailCounts
public import Proofs.Beal.ElevenSplitTags
public import Proofs.Beal.ElevenWeilWeightBounds

/-! # The exact tail slice: norms in (A, B] (B118)

B91's signed tail `signedTail X w A χ` runs over the prime powers `(𝔭, j)` with `A < N𝔭 ≤ X`.
For `A ≤ B` it splits as the **slice** of base norms in `(A, B]` plus the tail above `B`
(`signedTail_eq_slice_add`):

  `signedTail X w A χ = sliceSum X w A B χ + signedTail X w B χ`.

This file bounds `-sliceSum` by a rational number checked from a finite certificate, for every
character `χ` (no hypothesis on `χ` is needed). The glue `neg_signedTail_le_of_slice` then gives
`-signedTail X w A χ ≤ T + R` from any bound `R` on `-signedTail X w B χ`, for instance codex's
wheel (B108, `eleven_signedTail_loss_le_wheel`) instantiated with cutoff `B`. Consecutive windows
`(A, B]`, `(B, C]`, … chain the same way, so a long range can be certified in short chunks.

## Accounting inside the slice

* **Blocks.** For every root record at `n ≡ 1 mod 5`, each Vieta root `c` of `G` passing the
  fifth-power test labels the block `fifthBlock X n (c % n)` (B83 split). Its cost is
  `3·w(n, 1)` (`fifthBlock_lower_bound`), and it removes five terms at `(n, 1)`
  (`vieta_block_count`), the credit used below.
* **Rest.** Every other term is bounded by its absolute weight, grouped by norm and exponent with a
  count bound `k` per norm. The norms come from two computable lists, so the cover argument needs
  no search:
  (i) every `n ∈ (A, B]` with `n ≡ ±1 mod 11` and `gcd(n, 30030) = 1`, each with a record
  (`rangeList`, checked by list equality; a prime above `13` is coprime to `30030`); and
  (ii) the prime powers `p^f ∈ (A, B]`, `f ≥ 2`, outside list (i) (that is, `n ≢ ±1 mod 11` or
  `gcd(n, 30030) > 1`) with `p ≤ 13`, `p ≡ ±1 mod 11` or `f ≥ 5` (`walkCond`). The other prime
  powers carry no prime (`atMostPrimes_zero_of_small_degree`), and first powers off `±1 mod 11`
  carry none either (`atMostPrimes_zero_of_residue`). The primes 2 and 5 are not excluded: all
  their powers `2^f`, `5^f` in the window are charged `25/f`.
* **Records.** `roots c₀ … c₄ k` (B83's root record, so at most `k` primes when `n` is prime),
  `split d` (`1 < d < n`, `d ∣ n`, `gcd(d, n/d) = 1`, so `n` is not a prime power and carries no
  prime) and `power p f` (`n = p^f` with `p` prime by trial division, so at most `25/f` primes).
* **Primality without a primality test.** A root record does not prove that `n` is prime. The
  certificate also lists all prime powers `p^f ∈ (A, B]` with `f ≥ 2`, checked complete against a
  trial-division enumeration over `p ≤ √B` (`ppChecked`), and a root record must avoid that list.
  Then `n` is prime or carries no prime at all (`prime_or_zero`), and in the second case its
  blocks are empty and its counts are zero, so neither the cost nor the credit can be wrong.
* **Weights.** For `w = primeWeight b15Width`, `|w(q, j)| = scalarWeight(q^j)/j`. A weight bin
  `[lo, hi]` carries upper values `ups[i] ≥ scalarWeight(lo^(1+i))` for every `i` with
  `lo^(1+i) ≤ X`. Since `scalarWeight` decreases on `[4, ∞)`, they bound every `q ∈ [lo, hi]`.

`totalAux` walks the entries once against a sorted bin list, as in B114, and returns `none` if an
entry with a positive budget has no bin. Main results: `neg_sliceSum_le_budget` (real-valued, any
nonnegative weight) and `neg_sliceSum_le` (rational, B15 weight).
-/

@[expose] public section

namespace Proofs.Beal.ElevenTailExact

open NumberField IsDedekindDomain Finset ElevenWeilInterface ElevenSignedTail ElevenRootCount
  ElevenWeilTailCounts ElevenSplitTags ElevenWeilWeightBounds ElevenWeilPrimeWeight
  ElevenClassCharacterTest ElevenWeilShape ElevenWeilAutocorrelation

set_option Elab.async false

/-! ## Computable certificate data -/

/-- Trial division, copied from `ElevenHeadTags`. -/
def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (Nat.sqrt p - 1)).all (fun d => p % d != 0)

theorem trialPrime_sound {p : ℕ} (h : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hle hdvd => ?_⟩
  apply h.2 m _ (Nat.mod_eq_zero_of_dvd hdvd)
  rw [List.mem_range'_1]
  omega

/-- Trial division accepts every prime. -/
theorem trialPrime_complete {p : ℕ} (hp : p.Prime) : trialPrime p = true := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq]
  refine ⟨hp.two_le, fun d hd h0 => ?_⟩
  rw [List.mem_range'_1] at hd
  have hs : Nat.sqrt p < p := Nat.sqrt_lt_self hp.one_lt
  have hs0 : 0 < Nat.sqrt p := Nat.sqrt_pos.mpr hp.pos
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- All pairs `(p, f)` with `p ≤ √B` passing trial division, `2 ≤ f` and `p^f ∈ (A, B]`. -/
def ppEnum (A B : ℕ) : List (ℕ × ℕ) :=
  (List.range' 2 (Nat.sqrt B - 1)).flatMap fun p =>
    if trialPrime p then
      ((List.range' 2 (Nat.log2 B - 1)).filter fun f => decide (A < p ^ f ∧ p ^ f ≤ B)).map
        fun f => (p, f)
    else []

theorem mem_ppEnum {A B p f : ℕ} (hp : p.Prime) (hf : 2 ≤ f) (hA : A < p ^ f) (hB : p ^ f ≤ B) :
    (p, f) ∈ ppEnum A B := by
  have hp2 : p ^ 2 ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  have hsq : p ≤ Nat.sqrt B := Nat.le_sqrt.mpr (by nlinarith)
  have h2f : 2 ^ f ≤ p ^ f := Nat.pow_le_pow_left hp.two_le f
  have hB0 : B ≠ 0 := by omega
  have hlog : f ≤ Nat.log2 B := (Nat.le_log2 hB0).mpr (h2f.trans hB)
  rw [ppEnum, List.mem_flatMap]
  refine ⟨p, List.mem_range'_1.mpr ⟨hp.two_le, by omega⟩, ?_⟩
  rw [ite_eq_left (trialPrime_complete hp)]
  exact List.mem_map.mpr ⟨f, List.mem_filter.mpr
    ⟨List.mem_range'_1.mpr ⟨hf, by omega⟩, decide_eq_true ⟨hA, hB⟩⟩, rfl⟩

/-- The norms of list (i): `n ∈ (A, B]` with `n ≡ ±1 mod 11` and `gcd(n, 30030) = 1`, in
increasing order. Every prime above `13` in the window is coprime to `30030`. -/
def rangeList (A B : ℕ) : List ℕ :=
  (List.range' (A + 1) (B - A)).filter fun n =>
    decide ((n % 11 = 1 ∨ n % 11 = 10) ∧ Nat.Coprime n 30030)

theorem mem_rangeList {A B n : ℕ} :
    n ∈ rangeList A B ↔ A < n ∧ n ≤ B ∧ ((n % 11 = 1 ∨ n % 11 = 10) ∧ Nat.Coprime n 30030) := by
  simp only [rangeList, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩

/-- A prime above `13` is coprime to `30030 = 2·3·5·7·11·13`. -/
theorem coprime_30030 {p : ℕ} (hp : p.Prime) (h13 : 13 < p) : Nat.Coprime p 30030 := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_
  rw [show (30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 by norm_num] at h
  simp only [hp.dvd_mul] at h
  rcases h with ((((h | h) | h) | h) | h) | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega

/-- A per-norm record of list (i). -/
inductive TailRecord where
  /-- B83's root record: `G ≡ ∏ (Y − cᵢ)` modulo `n`, at most `k` primes if `n` is prime. -/
  | roots (c₀ c₁ c₂ c₃ c₄ k : ℕ)
  /-- A coprime splitting `n = d · (n / d)`: `n` is not a prime power. -/
  | split (d : ℕ)
  /-- `n = p ^ f` with `p` prime. -/
  | power (p f : ℕ)
deriving Repr

/-- The Vieta roots of a root record. -/
def rootsList : TailRecord → List ℕ
  | .roots c₀ c₁ c₂ c₃ c₄ _ => [c₀, c₁, c₂, c₃, c₄]
  | _ => []

/-- The block labels of a record at `n`: for `n ≡ 1 mod 5`, one label `(n, c % n)` per Vieta root
passing the fifth-power test. -/
def labels (n : ℕ) (r : TailRecord) : List (ℕ × ℕ) :=
  if n % 5 = 1 then
    ((rootsList r).filter fun c => decide (powMod n c ((n - 1) / 5) = 1)).map fun c => (n, c % n)
  else []

/-- A prime-power entry `(n, p, f)`: `p` prime by trial division, `2 ≤ f`, `n = p^f ∈ (A, B]`. -/
def ppEntryChecked (A B : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  trialPrime e.2.1 && decide (2 ≤ e.2.2 ∧ e.2.1 ^ e.2.2 = e.1 ∧ A < e.1 ∧ e.1 ≤ B)

/-- The prime-power list is sound and contains every pair of the enumeration. -/
def ppChecked (A B : ℕ) (pps : List (ℕ × ℕ × ℕ)) : Bool :=
  pps.all (ppEntryChecked A B) &&
    (ppEnum A B).all fun pf => pps.any fun e => decide (e.2.1 = pf.1 ∧ e.2.2 = pf.2)

/-- The record checker. A root record must avoid the prime-power list and have distinct labels. -/
def recChecked (pps : List (ℕ × ℕ × ℕ)) : ℕ × TailRecord → Bool
  | (n, .roots c₀ c₁ c₂ c₃ c₄ k) =>
      rootRecordChecked n (.roots c₀ c₁ c₂ c₃ c₄ k) &&
        !(pps.any fun e => decide (e.1 = n)) &&
        decide (labels n (.roots c₀ c₁ c₂ c₃ c₄ k)).Nodup
  | (n, .split d) => decide (1 < d ∧ d < n ∧ n % d = 0 ∧ Nat.Coprime d (n / d))
  | (n, .power p f) => trialPrime p && decide (1 ≤ f ∧ p ^ f = n)

/-- One norm of the rest: count bound `k`, credit `c` at exponent `1`, and `nb` blocks. -/
structure Entry where
  q : ℕ
  k : ℕ
  c : ℕ
  nb : ℕ
deriving DecidableEq, Inhabited, Repr

def entryOf : ℕ × TailRecord → Entry
  | (n, .roots c₀ c₁ c₂ c₃ c₄ k) =>
      ⟨n, k, 5 * (labels n (.roots c₀ c₁ c₂ c₃ c₄ k)).length,
        (labels n (.roots c₀ c₁ c₂ c₃ c₄ k)).length⟩
  | (n, .split _) => ⟨n, 0, 0, 0⟩
  | (n, .power _ f) => ⟨n, 25 / f, 0, 0⟩

/-- The prime powers of list (ii). -/
def walkCond (e : ℕ × ℕ × ℕ) : Bool :=
  decide ((¬(e.1 % 11 = 1 ∨ e.1 % 11 = 10) ∨ ¬Nat.Coprime e.1 30030) ∧
    (e.2.1 ≤ 13 ∨ e.2.1 % 11 = 1 ∨ e.2.1 % 11 = 10 ∨ 5 ≤ e.2.2))

/-- All entries: the records of list (i), then the prime powers of list (ii). -/
def entries (recs : List (ℕ × TailRecord)) (pps : List (ℕ × ℕ × ℕ)) : List Entry :=
  recs.map entryOf ++ (pps.filter walkCond).map fun e => ⟨e.1, 25 / e.2.2, 0, 0⟩

/-- All block labels. -/
def blockLabels (recs : List (ℕ × TailRecord)) : List (ℕ × ℕ) :=
  recs.flatMap fun r => labels r.1 r.2

/-- The count left after the credit at exponent `j`. -/
def credTerm (k c j : ℕ) : ℕ := k - if j = 1 then c else 0

/-- A weight bin `[lo, hi]` with upper values `ups[i]` for `scalarWeight (lo^(1+i))`. -/
structure WBin where
  lo : ℕ
  hi : ℕ
  ups : List ℚ
deriving Repr

/-- Rational upper bound for `Σ_j credTerm·|w(q, j)|`, exponents `j, j+1, …`. -/
def expSum (X q k c : ℕ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | u :: us, j =>
      (if q ^ j ≤ X then (credTerm k c j : ℚ) * u / j else 0) + expSum X q k c us (j + 1)

/-- The rational budget of an entry placed in a bin. -/
def entryBound (X : ℕ) (b : WBin) (e : Entry) : ℚ :=
  3 * e.nb * b.ups.headD 0 + expSum X e.q e.k e.c b.ups 1

def binContrib (X : ℕ) (b : WBin) (e : Entry) : Option ℚ :=
  if 4 ≤ b.lo ∧ b.lo ≤ e.q ∧ e.q ≤ b.hi then some (entryBound X b e) else none

def fallback (X : ℕ) (bins : List WBin) (e : Entry) : Option ℚ :=
  match bins.find? (fun b => decide (b.lo ≤ e.q ∧ e.q ≤ b.hi)) with
  | some b => binContrib X b e
  | none => none

def optAdd : Option ℚ → Option ℚ → Option ℚ
  | some a, some b => some (a + b)
  | _, _ => none

/-- One pass over the entries. `rem` is the current suffix of the bin list. Entries with `k = 0`
and no block have zero budget and need no bin. -/
def totalAux (X : ℕ) (bins : List WBin) : List WBin → List Entry → Option ℚ
  | _, [] => some 0
  | rem, e :: es =>
    if e.k = 0 ∧ e.nb = 0 then totalAux X bins rem es else
    match rem.dropWhile (fun b => decide (b.hi < e.q)) with
    | b :: rest =>
      if b.lo ≤ e.q then optAdd (binContrib X b e) (totalAux X bins (b :: rest) es)
      else optAdd (fallback X bins e) (totalAux X bins rem es)
    | [] => optAdd (fallback X bins e) (totalAux X bins rem es)

/-- The final rational check `total ≤ T`. -/
def totalCheck (X : ℕ) (bins : List WBin) (es : List Entry) (T : ℚ) : Bool :=
  match totalAux X bins bins es with
  | some v => decide (v ≤ T)
  | none => false

/-! ## Weight bins from endpoint certificates -/

/-- The facts a weight bin needs: every exponent with `lo^j ≤ X` has an upper value. -/
def WBin.Valid (X : ℕ) (b : WBin) : Prop :=
  4 ≤ b.lo ∧ b.ups ≠ [] ∧ X < b.lo ^ (b.ups.length + 1) ∧
    ∀ i < b.ups.length, scalarWeight ((b.lo ^ (1 + i) : ℕ) : ℝ) ≤ (b.ups.getD i 0 : ℝ)

/-- A weight bin with one B105 endpoint record per exponent (lower value, record). -/
structure WBinCert where
  bin : WBin
  ends : List (ℚ × Endpoint)

def checkUps (lo : ℕ) : ℕ → List ℚ → List (ℚ × Endpoint) → Bool
  | _, [], [] => true
  | j, u :: us, (l, r) :: es => Endpoint.checked (lo ^ j) l u r && checkUps lo (j + 1) us es
  | _, _, _ => false

theorem checkUps_sound {lo : ℕ} : ∀ (j : ℕ) (us : List ℚ) (es : List (ℚ × Endpoint)),
    checkUps lo j us es = true →
      ∀ i < us.length, scalarWeight ((lo ^ (j + i) : ℕ) : ℝ) ≤ (us.getD i 0 : ℝ)
  | _, [], [], _ => by simp
  | j, u :: us, (l, r) :: es, h => by
    simp only [checkUps, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using (Endpoint.sound h.1).2
    | succ i =>
      have := checkUps_sound (j + 1) us es h.2 i (by simpa using hi)
      rw [show j + (i + 1) = j + 1 + i by omega]
      simpa using this
  | _, [], _ :: _, h => by simp [checkUps] at h
  | _, _ :: _, [], h => by simp [checkUps] at h

def WBinCert.checked (X : ℕ) (c : WBinCert) : Bool :=
  decide (4 ≤ c.bin.lo) && !c.bin.ups.isEmpty && decide (X < c.bin.lo ^ (c.bin.ups.length + 1)) &&
    checkUps c.bin.lo 1 c.bin.ups c.ends

theorem WBinCert.sound {X : ℕ} {c : WBinCert} (h : c.checked X = true) : c.bin.Valid X := by
  simp only [WBinCert.checked, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, checkUps_sound 1 _ _ h.2⟩

/-- Checked certificates give valid bins. Split a long list with `List.all_append`. -/
theorem valid_of_all {X : ℕ} {cs : List WBinCert} (h : cs.all (WBinCert.checked X) = true) :
    ∀ b ∈ cs.map WBinCert.bin, b.Valid X := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact WBinCert.sound (List.all_eq_true.mp h c hc)


/-! ## The slice and the generic block-and-count bound -/

section Generic

open scoped Classical

variable {L : Type*} [Field L] [NumberField L]

variable (L) in
/-- The prime powers of B91's tail above `A` whose base norm is at most `B`. -/
noncomputable def slice (X A B : ℕ) : Finset (PrimePower L) :=
  (tailPowers L X A).filter fun a => primeNorm a.1 ≤ B

/-- The signed contribution of the slice. -/
noncomputable def sliceSum (X : ℕ) (w : ℕ → ℕ → ℝ) (A B : ℕ) (χ : ClassGroup (𝓞 L) →* ℤˣ) : ℝ :=
  ∑ a ∈ slice L X A B, contribution w χ a

theorem mem_slice {X A B : ℕ} {a : PrimePower L} :
    a ∈ slice L X A B ↔ a ∈ tailPowers L X A ∧ primeNorm a.1 ≤ B := by
  simp only [slice, mem_filter]

/-- **Splitting the tail.** The tail above `A` is the slice `(A, B]` plus the tail above `B`. -/
theorem signedTail_eq_slice_add {X A B : ℕ} (hAB : A ≤ B) (w : ℕ → ℕ → ℝ)
    (χ : ClassGroup (𝓞 L) →* ℤˣ) :
    signedTail X w A χ = sliceSum X w A B χ + signedTail X w B χ := by
  have h : tailPowers L X B = (tailPowers L X A).filter fun a => ¬ primeNorm a.1 ≤ B := by
    ext a
    simp only [mem_tailPowers, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, by omega, h3⟩, by omega⟩
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      exact ⟨h1, by omega, h3⟩
  rw [signedTail, signedTail, sliceSum, slice, h]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- **Composition.** A slice bound and a bound above `B` give a bound above `A`. -/
theorem neg_signedTail_le_of_slice {X A B : ℕ} (hAB : A ≤ B) (w : ℕ → ℕ → ℝ)
    (χ : ClassGroup (𝓞 L) →* ℤˣ) {T R : ℝ} (hT : -sliceSum X w A B χ ≤ T)
    (hR : -signedTail X w B χ ≤ R) : -signedTail X w A χ ≤ T + R := by
  rw [signedTail_eq_slice_add hAB w χ]
  linarith

/-- B91's block bound for an arbitrary finite set `t` of prime powers. -/
theorem neg_sum_le_of_blocks {ι : Type*} (w : ℕ → ℕ → ℝ) (χ : ClassGroup (𝓞 L) →* ℤˣ)
    (t : Finset (PrimePower L)) (s : Finset ι) (blocks : ι → Finset (PrimePower L))
    (disj : (s : Set ι).PairwiseDisjoint blocks) (inside : ∀ i ∈ s, blocks i ⊆ t)
    (cost : ι → ℝ) (rest : ℝ)
    (hb : ∀ i ∈ s, -cost i ≤ ∑ a ∈ blocks i, contribution w χ a)
    (hr : ∑ a ∈ t \ s.biUnion blocks, |w (primeNorm a.1) a.2| ≤ rest) :
    -(∑ a ∈ t, contribution w χ a) ≤ (∑ i ∈ s, cost i) + rest := by
  have sub : s.biUnion blocks ⊆ t := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
    exact inside i hi ha
  have hblocks := Finset.sum_le_sum hb
  rw [Finset.sum_neg_distrib, ← Finset.sum_biUnion disj] at hblocks
  have hrest := Finset.sum_le_sum (s := t \ s.biUnion blocks)
    (f := fun a => -|w (primeNorm a.1) a.2|) (g := contribution w χ) fun a _ => by
      rcases signVal_eq_one_or (χ (primeClass a.1) ^ a.2) with h | h <;>
        rw [contribution, h]
      · simpa using neg_abs_le (w (primeNorm a.1) a.2)
      · simpa using neg_le_neg (le_abs_self (w (primeNorm a.1) a.2))
  rw [Finset.sum_neg_distrib] at hrest
  have hparts := Finset.sum_sdiff (f := contribution w χ) sub
  linarith

/-- The real budget of an entry for its unblocked terms. -/
noncomputable def restBudget (X : ℕ) (w : ℕ → ℕ → ℝ) (e : Entry) : ℝ :=
  ∑ j ∈ exponents X e.q, (credTerm e.k e.c j : ℝ) * |w e.q j|

theorem restBudget_nonneg (X : ℕ) (w : ℕ → ℕ → ℝ) (e : Entry) : 0 ≤ restBudget X w e :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- A sum over the distinct elements of a list is at most the list sum, for nonnegative terms. -/
theorem sum_toFinset_le {α : Type*} [DecidableEq α] (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) : ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have ha := hf a List.mem_cons_self
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      linarith
    · rw [sum_insert h]
      linarith

/-- **Grouped rest bound with list entries.** Every unblocked term must have its norm among the
entries, and each entry bounds the unblocked count of every exponent. Repeated norms are allowed. -/
theorem rest_le_entries (X : ℕ) (w : ℕ → ℕ → ℝ) (t u : Finset (PrimePower L))
    (hexp : ∀ a ∈ t \ u, a.2 ∈ exponents X (primeNorm a.1)) (E : List Entry)
    (cover : ∀ a ∈ t \ u, ∃ e ∈ E, e.q = primeNorm a.1)
    (hcount : ∀ e ∈ E, ∀ j, (fiber (t \ u) (e.q, j)).card ≤ credTerm e.k e.c j) :
    ∑ a ∈ t \ u, |w (primeNorm a.1) a.2| ≤ (E.map (restBudget X w)).sum := by
  set Q := (t \ u).image fun a => primeNorm a.1
  let pick : ℕ → Entry := fun q => if h : ∃ e ∈ E, e.q = q then h.choose else default
  have hpick : ∀ q ∈ Q, pick q ∈ E ∧ (pick q).q = q := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
    have h := cover a ha
    simp only [pick, dite_eq_left h]
    exact h.choose_spec
  let bins := (Q ×ˢ Icc 1 X).filter fun b : ℕ × ℕ => b.1 ^ b.2 ≤ X
  have hcov : ∀ a ∈ t \ u, normExponent a ∈ bins := by
    intro a ha
    have h := mem_exponents.mp (hexp a ha)
    simp only [bins, mem_filter, mem_product, mem_Icc, normExponent]
    exact ⟨⟨mem_image_of_mem _ ha, h.1⟩, h.2⟩
  rw [sum_abs_eq_grouped _ bins hcov]
  calc ∑ b ∈ bins, ((fiber (t \ u) b).card : ℝ) * |w b.1 b.2|
      ≤ ∑ b ∈ bins, (credTerm (pick b.1).k (pick b.1).c b.2 : ℝ) * |w b.1 b.2| := by
        apply sum_le_sum
        intro b hb
        have hbQ : b.1 ∈ Q := (mem_product.mp (mem_filter.mp hb).1).1
        obtain ⟨hE, hq⟩ := hpick b.1 hbQ
        have h := hcount _ hE b.2
        rw [hq] at h
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)
    _ = ∑ q ∈ Q, restBudget X w (pick q) := by
        rw [sum_filter, sum_product]
        refine sum_congr rfl fun q hq => ?_
        rw [restBudget, (hpick q hq).2, exponents, sum_filter]
    _ = ∑ e ∈ Q.image pick, restBudget X w e := by
        refine (sum_image fun x hx y hy hxy => ?_).symm
        rw [← (hpick x hx).2, ← (hpick y hy).2]
        exact congrArg Entry.q hxy
    _ ≤ ∑ e ∈ E.toFinset, restBudget X w e := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨q, hq, rfl⟩ := mem_image.mp he
          exact List.mem_toFinset.mpr (hpick q hq).1
        · intro e _ _
          exact restBudget_nonneg X w e
    _ ≤ _ := sum_toFinset_le E _ fun e _ => restBudget_nonneg X w e

end Generic

/-! ## Soundness of the records for the degree-25 field -/

section Eleven

open scoped Classical

/-- A count bound zero from the absence of any prime of that norm. -/
theorem atMostPrimes_zero_of_forall {L : Type*} [Field L] [NumberField L] {n : ℕ}
    (h : ∀ v : HeightOneSpectrum (𝓞 L), primeNorm v ≠ n) : AtMostPrimes L n 0 := by
  intro s hs
  rw [Nat.le_zero, card_eq_zero]
  exact eq_empty_of_forall_notMem fun v hv => h v (hs v hv)

theorem ne_of_atMostPrimes_zero {L : Type*} [Field L] [NumberField L] {n : ℕ}
    (h : AtMostPrimes L n 0) (v : HeightOneSpectrum (𝓞 L)) : primeNorm v ≠ n := by
  intro hv
  have := h {v} (by simpa using hv)
  simp at this

theorem ppChecked_sound {A B : ℕ} {pps : List (ℕ × ℕ × ℕ)} (h : ppChecked A B pps = true)
    {e : ℕ × ℕ × ℕ} (he : e ∈ pps) :
    e.2.1.Prime ∧ 2 ≤ e.2.2 ∧ e.2.1 ^ e.2.2 = e.1 ∧ A < e.1 ∧ e.1 ≤ B := by
  simp only [ppChecked, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 e he
  simp only [ppEntryChecked, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨trialPrime_sound h1.1, h1.2⟩

theorem ppChecked_complete {A B : ℕ} {pps : List (ℕ × ℕ × ℕ)} (h : ppChecked A B pps = true)
    {p f : ℕ} (hp : p.Prime) (hf : 2 ≤ f) (hA : A < p ^ f) (hB : p ^ f ≤ B) :
    (p ^ f, p, f) ∈ pps := by
  have h2 := h
  simp only [ppChecked, Bool.and_eq_true, List.all_eq_true] at h2
  have := h2.2 _ (mem_ppEnum hp hf hA hB)
  obtain ⟨e, he, hpf⟩ := List.any_eq_true.mp this
  simp only [decide_eq_true_eq] at hpf
  have hs := ppChecked_sound h he
  obtain ⟨n, p', f'⟩ := e
  simp only at hpf hs
  obtain ⟨rfl, rfl⟩ := hpf
  rw [hs.2.2.1]
  exact he

/-- **Prime or empty.** A norm in `(A, B]` that avoids the complete prime-power list is prime or
carries no prime of the degree-25 field. -/
theorem prime_or_zero {A B : ℕ} {pps : List (ℕ × ℕ × ℕ)} (hpp : ppChecked A B pps = true)
    {n : ℕ} (hA : A < n) (hB : n ≤ B) (hn : (pps.any fun e => decide (e.1 = n)) = false) :
    n.Prime ∨ AtMostPrimes ElevenSelmerField n 0 := by
  by_cases hp : n.Prime
  · exact Or.inl hp
  refine Or.inr (atMostPrimes_zero_of_forall fun v hv => ?_)
  obtain ⟨p, f, hp', hf, hpf⟩ := (isPrimePow_nat_iff _).mp (hv ▸ isPrimePow_primeNorm v)
  rcases Nat.lt_or_ge f 2 with h | h
  · obtain rfl : f = 1 := by omega
    exact hp (by simpa [← hpf] using hp')
  · have hm := ppChecked_complete hpp hp' h (hpf ▸ hA) (hpf ▸ hB)
    have : (pps.any fun e => decide (e.1 = n)) = true :=
      List.any_eq_true.mpr ⟨_, hm, by simpa using hpf⟩
    rw [hn] at this
    exact Bool.false_ne_true this

/-- A coprime splitting rules out a prime power. -/
theorem not_isPrimePow_of_split {n d : ℕ} (h1 : 1 < d) (h2 : d < n) (h3 : n % d = 0)
    (hc : Nat.Coprime d (n / d)) : ¬ IsPrimePow n := by
  intro hpp
  obtain ⟨p, f, hp, hf, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mod_eq_zero h3)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h1
  have haf : a < f := (Nat.pow_lt_pow_iff_right hp.one_lt).mp h2
  rw [Nat.pow_div ha hp.pos] at hc
  have hpp' : Nat.Coprime p p :=
    Nat.Coprime.coprime_dvd_left (dvd_pow_self p ha0)
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) hc)
  exact hp.one_lt.ne' ((Nat.coprime_self p).mp hpp')

theorem entryOf_q : ∀ r : ℕ × TailRecord, (entryOf r).q = r.1
  | (_, .roots ..) => rfl
  | (_, .split _) => rfl
  | (_, .power ..) => rfl

theorem entryOf_nb : ∀ r : ℕ × TailRecord, (entryOf r).nb = (labels r.1 r.2).length
  | (_, .roots ..) => rfl
  | (n, .split _) => by simp [entryOf, labels, rootsList]
  | (n, .power ..) => by simp [entryOf, labels, rootsList]

theorem mem_labels {n : ℕ} {r : TailRecord} {i : ℕ × ℕ} (hi : i ∈ labels n r) :
    n % 5 = 1 ∧ ∃ c ∈ rootsList r, powMod n c ((n - 1) / 5) = 1 ∧ i = (n, c % n) := by
  unfold labels at hi
  split_ifs at hi with h5
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨c, ⟨hc, ht⟩, rfl⟩ := hi
    exact ⟨h5, c, hc, ht, rfl⟩
  · simp at hi

/-- The cost side: one block bound `3·w(n, 1)` per label. -/
theorem sum_labels_cost (recs : List (ℕ × TailRecord)) (f : ℕ → ℝ) :
    ((blockLabels recs).map fun i => 3 * f i.1).sum =
      (recs.map fun r => 3 * ((entryOf r).nb : ℝ) * f (entryOf r).q).sum := by
  induction recs with
  | nil => simp [blockLabels]
  | cons r recs ih =>
    rw [blockLabels, List.flatMap_cons, List.map_append, List.sum_append, ← blockLabels, ih,
      List.map_cons, List.sum_cons, entryOf_nb, entryOf_q]
    congr 1
    have hl : ∀ i ∈ labels r.1 r.2, i.1 = r.1 := fun i hi => by
      obtain ⟨-, c, -, -, rfl⟩ := mem_labels hi
      rfl
    rw [List.map_congr_left (fun i hi => by rw [hl i hi]), List.map_const', List.sum_replicate,
      nsmul_eq_mul]
    ring

/-- The real budget of an entry, blocks included. -/
noncomputable def budget (X : ℕ) (w : ℕ → ℕ → ℝ) (e : Entry) : ℝ :=
  3 * e.nb * w e.q 1 + restBudget X w e

/-- **Real-valued slice bound.** For any nonnegative weight and any character, the signed loss of
the slice `(A, B]` is at most the sum of the entry budgets. -/
theorem neg_sliceSum_le_budget {X A B : ℕ} (h13 : 13 ≤ A) (hBX : B ≤ X)
    (recs : List (ℕ × TailRecord)) (pps : List (ℕ × ℕ × ℕ))
    (hrange : recs.map Prod.fst = rangeList A B) (hpp : ppChecked A B pps = true)
    (hrecs : recs.all (recChecked pps) = true)
    (w : ℕ → ℕ → ℝ) (hw : ∀ q j, 0 ≤ w q j) (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) :
    -sliceSum X w A B χ ≤ ((entries recs pps).map (budget X w)).sum := by
  set t := slice ElevenSelmerField X A B with ht
  set s := (blockLabels recs).toFinset with hs
  let blocks : ℕ × ℕ → Finset (PrimePower ElevenSelmerField) := fun i => fifthBlock X i.1 i.2
  set u := s.biUnion blocks with hu
  have hok : ∀ r ∈ recs, recChecked pps r = true := fun r hr => List.all_eq_true.mp hrecs r hr
  have hin : ∀ r ∈ recs, A < r.1 ∧ r.1 ≤ B ∧ ((r.1 % 11 = 1 ∨ r.1 % 11 = 10) ∧
      Nat.Coprime r.1 30030) := fun r hr =>
    mem_rangeList.mp (hrange ▸ List.mem_map_of_mem hr)
  -- Facts about a root record.
  have hroots : ∀ n c₀ c₁ c₂ c₃ c₄ k, (n, TailRecord.roots c₀ c₁ c₂ c₃ c₄ k) ∈ recs →
      rootRecordChecked n (.roots c₀ c₁ c₂ c₃ c₄ k) = true ∧
      (n.Prime ∨ AtMostPrimes ElevenSelmerField n 0) ∧
      (labels n (.roots c₀ c₁ c₂ c₃ c₄ k)).Nodup := by
    intro n c₀ c₁ c₂ c₃ c₄ k hr
    have h := hok _ hr
    simp only [recChecked, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨h.1.1, prime_or_zero hpp (hin _ hr).1 (hin _ hr).2.1 h.1.2, h.2⟩
  -- Facts about a label.
  have hlabel : ∀ i ∈ s, ∃ n c₀ c₁ c₂ c₃ c₄ k, (n, TailRecord.roots c₀ c₁ c₂ c₃ c₄ k) ∈ recs ∧
      i ∈ labels n (.roots c₀ c₁ c₂ c₃ c₄ k) := by
    intro i hi
    obtain ⟨⟨n, r⟩, hr, hir⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
    cases r with
    | roots c₀ c₁ c₂ c₃ c₄ k => exact ⟨n, c₀, c₁, c₂, c₃, c₄, k, hr, hir⟩
    | split d => simp [labels, rootsList] at hir
    | power p f => simp [labels, rootsList] at hir
  have disj : (s : Set (ℕ × ℕ)).PairwiseDisjoint blocks := fifthBlock_pairwiseDisjoint X _
  have inside : ∀ i ∈ s, blocks i ⊆ t := by
    intro i hi a ha
    obtain ⟨n, c₀, c₁, c₂, c₃, c₄, k, hr, hir⟩ := hlabel i hi
    obtain ⟨-, c, -, -, rfl⟩ := mem_labels hir
    obtain ⟨hA, hB, -⟩ := hin _ hr
    obtain ⟨-, hn, -, -⟩ := mem_fifthBlock.mp ha
    exact mem_slice.mpr ⟨fifthBlock_subset_tail hA _ ha, hn.le.trans hB⟩
  have hsub : u ⊆ t := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
    exact inside i hi ha
  have hb : ∀ i ∈ s, -(3 * w i.1 1) ≤ ∑ a ∈ blocks i, contribution w χ a := by
    intro i hi
    obtain ⟨n, c₀, c₁, c₂, c₃, c₄, k, hr, hir⟩ := hlabel i hi
    obtain ⟨h5, c, -, -, rfl⟩ := mem_labels hir
    obtain ⟨hrc, hdich, -⟩ := hroots _ _ _ _ _ _ _ hr
    rcases hdich with hp | hz
    · have : Fact n.Prime := ⟨hp⟩
      simp only [rootRecordChecked, Bool.and_eq_true, decide_eq_true_eq] at hrc
      exact fifthBlock_lower_bound
        (ElevenHeadSum.good_of_not_dvd fun hd => hrc.1.1 (Nat.mod_eq_zero_of_dvd hd)) h5 χ w
        (hw n 1) X (c % n)
    · have he : blocks (n, c % n) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        exact ne_of_atMostPrimes_zero hz a.1 (mem_fifthBlock.mp ha).2.1
      rw [he, sum_empty]
      linarith [hw n 1]
  -- The count of every entry.
  have hfib : ∀ q j k, AtMostPrimes ElevenSelmerField q k → (fiber (t \ u) (q, j)).card ≤ k :=
    fun q j k hk => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (fiber_card_le t hk)
  have hcount : ∀ e ∈ entries recs pps, ∀ j, (fiber (t \ u) (e.q, j)).card ≤ credTerm e.k e.c j := by
    intro e he j
    rcases List.mem_append.mp he with he | he
    · obtain ⟨⟨n, r⟩, hr, rfl⟩ := List.mem_map.mp he
      cases r with
      | roots c₀ c₁ c₂ c₃ c₄ k =>
        obtain ⟨hrc, hdich, hnd⟩ := hroots _ _ _ _ _ _ _ hr
        rcases hdich with hp | hz
        · have : Fact n.Prime := ⟨hp⟩
          have hk := atMostPrimes_of_rootRecord hp hrc
          have hgood : (14080 : ZMod n) ≠ 0 := by
            simp only [rootRecordChecked, Bool.and_eq_true, decide_eq_true_eq] at hrc
            exact ElevenHeadSum.good_of_not_dvd fun hd => hrc.1.1 (Nat.mod_eq_zero_of_dvd hd)
          have hv : vietaChecked n c₀ c₁ c₂ c₃ c₄ = true := by
            simp only [rootRecordChecked, Bool.and_eq_true] at hrc
            exact hrc.1.2
          apply sdiff_fiber_card_le t u hsub (n, j) hk
          split_ifs with hj
          · subst hj
            -- The credit: five removed terms per label.
            rw [hu, fiber_biUnion_card s blocks disj]
            set lab := (labels n (.roots c₀ c₁ c₂ c₃ c₄ k)).toFinset
            have hlab : lab ⊆ s := fun i hi => List.mem_toFinset.mpr
              (List.mem_flatMap.mpr ⟨_, hr, List.mem_toFinset.mp hi⟩)
            have hfive : ∀ i ∈ lab, (fiber (blocks i) (n, 1)).card = 5 := by
              intro i hi
              obtain ⟨h5, c, hc, ht, rfl⟩ := mem_labels (List.mem_toFinset.mp hi)
              exact vieta_block_count hgood h5 hv hc ht ((hin _ hr).2.1.trans hBX)
            calc 5 * (labels n (.roots c₀ c₁ c₂ c₃ c₄ k)).length = ∑ i ∈ lab, 5 := by
                  rw [sum_const, smul_eq_mul, List.toFinset_card_of_nodup hnd, mul_comm]
              _ = ∑ i ∈ lab, (fiber (blocks i) (n, 1)).card := sum_congr rfl fun i hi => (hfive i hi).symm
              _ ≤ ∑ i ∈ s, (fiber (blocks i) (n, 1)).card :=
                  sum_le_sum_of_subset_of_nonneg hlab fun _ _ _ => Nat.zero_le _
          · exact Nat.zero_le _
        · exact (hfib n j 0 hz).trans (Nat.zero_le _)
      | split d =>
        have h := hok _ hr
        simp only [recChecked, decide_eq_true_eq] at h
        exact (hfib n j 0 (atMostPrimes_zero_of_not_isPrimePow
          (not_isPrimePow_of_split h.1 h.2.1 h.2.2.1 h.2.2.2))).trans (Nat.zero_le _)
      | power p f =>
        have h := hok _ hr
        simp only [recChecked, Bool.and_eq_true, decide_eq_true_eq] at h
        have hk := eleven_atMostPrimes_prime_pow (trialPrime_sound h.1) h.2.1
        rw [h.2.2] at hk
        simpa [entryOf, credTerm] using hfib n j _ hk
    · obtain ⟨⟨n, p, f⟩, hm, rfl⟩ := List.mem_map.mp he
      obtain ⟨hp, hf, hn, -⟩ := ppChecked_sound hpp (List.mem_filter.mp hm).1
      have hk := eleven_atMostPrimes_prime_pow hp (lt_of_lt_of_le (by norm_num) hf)
      simp only at hn
      rw [hn] at hk
      simpa [credTerm] using hfib n j _ hk
  -- Every unblocked term has its norm among the entries.
  have cover : ∀ a ∈ t \ u, ∃ e ∈ entries recs pps, e.q = primeNorm a.1 := by
    intro a ha
    obtain ⟨hat, hB⟩ := mem_slice.mp (mem_sdiff.mp ha).1
    obtain ⟨-, hA, -⟩ := mem_tailPowers.mp hat
    obtain ⟨p, f, hp, hf, hpf⟩ := (isPrimePow_nat_iff _).mp (isPrimePow_primeNorm a.1)
    by_cases hr : (primeNorm a.1 % 11 = 1 ∨ primeNorm a.1 % 11 = 10) ∧
        Nat.Coprime (primeNorm a.1) 30030
    · have hN := mem_rangeList.mpr ⟨hA, hB, hr⟩
      rw [← hrange] at hN
      obtain ⟨r, hrm, hr1⟩ := List.mem_map.mp hN
      exact ⟨entryOf r, List.mem_append_left _ (List.mem_map_of_mem hrm), by rw [entryOf_q, hr1]⟩
    · rcases Nat.lt_or_ge f 2 with h | h
      · obtain rfl : f = 1 := by omega
        rw [pow_one] at hpf
        subst hpf
        by_cases h1 : primeNorm a.1 % 11 = 1 ∨ primeNorm a.1 % 11 = 10
        · exact absurd ⟨h1, coprime_30030 hp (by omega)⟩ hr
        · push Not at h1
          exact absurd rfl (ne_of_atMostPrimes_zero
            (atMostPrimes_zero_of_residue hp (by omega) h1.1 h1.2) a.1)
      · by_cases hc : p ≤ 13 ∨ p % 11 = 1 ∨ p % 11 = 10 ∨ 5 ≤ f
        · have hm := ppChecked_complete hpp hp h (hpf ▸ hA) (hpf ▸ hB)
          have hwc : walkCond (p ^ f, p, f) = true := by
            simp only [walkCond, decide_eq_true_eq]
            exact ⟨not_and_or.mp (hpf ▸ hr), hc⟩
          exact ⟨⟨p ^ f, 25 / f, 0, 0⟩, List.mem_append_right _
            (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hm, hwc⟩, rfl⟩), hpf⟩
        · push Not at hc
          exact absurd hpf.symm (ne_of_atMostPrimes_zero
            (atMostPrimes_zero_of_small_degree hp (by omega) hc.2.1 hc.2.2.1 hf hc.2.2.2) a.1)
  have hexp : ∀ a ∈ t \ u, a.2 ∈ exponents X (primeNorm a.1) := fun a ha =>
    (mem_tailPowers.mp (mem_slice.mp (mem_sdiff.mp ha).1).1).2.2
  have hrest := rest_le_entries X w t u hexp _ cover hcount
  have hmain := neg_sum_le_of_blocks w χ t s blocks disj inside (fun i => 3 * w i.1 1) _ hb hrest
  -- The block costs are the `nb` parts of the budgets.
  have hcost : ∑ i ∈ s, 3 * w i.1 1 ≤
      ((entries recs pps).map fun e => 3 * (e.nb : ℝ) * w e.q 1).sum := by
    refine (sum_toFinset_le _ _ fun i _ => by linarith [hw i.1 1]).trans (le_of_eq ?_)
    have hzero : ∀ l : List (ℕ × ℕ × ℕ),
        ((l.map fun e => (⟨e.1, 25 / e.2.2, 0, 0⟩ : Entry)).map
          fun e => 3 * (e.nb : ℝ) * w e.q 1).sum = 0 := by
      intro l
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
      simp
    rw [sum_labels_cost recs (fun q => w q 1), entries, List.map_append, List.sum_append, hzero,
      add_zero, List.map_map]
    rfl
  have hsplit : ((entries recs pps).map (budget X w)).sum =
      ((entries recs pps).map fun e => 3 * (e.nb : ℝ) * w e.q 1).sum +
        ((entries recs pps).map (restBudget X w)).sum := by
    rw [← List.sum_map_add]
    rfl
  rw [sliceSum, ← ht, hsplit]
  linarith

end Eleven


/-! ## The rational walk for the B15 weight -/

section Rational

/-- The B15 weight. -/
local notation "pw" => primeWeight b15Width

/-- The exponents of a norm in a bin are the first `n` positive integers, filtered. -/
theorem exponents_eq_Ico {X q lo n : ℕ} (h2 : 2 ≤ lo) (hq : lo ≤ q) (hX : X < lo ^ (n + 1)) :
    exponents X q = (Ico 1 (1 + n)).filter fun j => q ^ j ≤ X := by
  ext j
  rw [mem_exponents_of_two_le (by omega : 2 ≤ q), mem_filter, mem_Ico]
  constructor
  · rintro ⟨h1, h2'⟩
    refine ⟨⟨h1, ?_⟩, h2'⟩
    by_contra hc
    have h3 : lo ^ (n + 1) ≤ q ^ (n + 1) := Nat.pow_le_pow_left hq _
    have h4 : q ^ (n + 1) ≤ q ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rintro ⟨⟨h1, -⟩, h2'⟩
    exact ⟨h1, h2'⟩

/-- One exponent at a time: the walk over the upper values bounds the Ico sum. -/
theorem expSum_ge {X q lo k c : ℕ} (h4 : 4 ≤ lo) (hq : lo ≤ q) :
    ∀ (us : List ℚ) (j : ℕ), 1 ≤ j →
      (∀ i < us.length, scalarWeight ((lo ^ (j + i) : ℕ) : ℝ) ≤ (us.getD i 0 : ℝ)) →
      ∑ j' ∈ Ico j (j + us.length),
          (if q ^ j' ≤ X then (credTerm k c j' : ℝ) * |pw q j'| else 0) ≤
        (expSum X q k c us j : ℝ)
  | [], j, _, _ => by simp [expSum]
  | u :: us, j, hj, hu => by
    rw [List.length_cons, sum_eq_sum_Ico_succ_bot (by omega : j < j + (us.length + 1)),
      show j + (us.length + 1) = j + 1 + us.length by omega, expSum]
    push_cast
    apply add_le_add
    · split_ifs with h
      · push_cast
        have hw : |pw q j| = scalarWeight ((q ^ j : ℕ) : ℝ) / j := by
          rw [abs_of_nonneg (primeWeight_nonneg _ _ _), primeWeight_eq_scalar_div (j := j) (by omega)]
        have hlo4 : ((lo ^ j : ℕ) : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by
          have : 4 ≤ lo ^ j := h4.trans (Nat.le_self_pow (by omega) lo)
          exact_mod_cast this)
        have hq4 : ((q ^ j : ℕ) : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by
          have : 4 ≤ q ^ j := (h4.trans hq).trans (Nat.le_self_pow (by omega) q)
          exact_mod_cast this)
        have hmono := scalarWeight_antitoneOn hlo4 hq4 (by exact_mod_cast Nat.pow_le_pow_left hq j)
        have hu0 : scalarWeight ((lo ^ j : ℕ) : ℝ) ≤ (u : ℝ) := by simpa using hu 0 (by simp)
        rw [hw, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hmono.trans hu0) (Nat.cast_nonneg j)) (Nat.cast_nonneg _)
      · simp
    · apply expSum_ge h4 hq us (j + 1) (by omega)
      intro i hi
      have := hu (i + 1) (by simp; omega)
      rw [show j + 1 + i = j + (i + 1) by omega]
      simpa using this

/-- **Per-entry bound.** For a valid bin `[lo, hi]` with `lo ≤ q`, the rational bound dominates the
real budget of the entry. -/
theorem budget_le_entryBound {X : ℕ} {b : WBin} (hb : b.Valid X) {e : Entry} (hlo : b.lo ≤ e.q) :
    budget X pw e ≤ (entryBound X b e : ℝ) := by
  obtain ⟨h4, hne, hX, hups⟩ := hb
  obtain ⟨u, us, hus⟩ := List.exists_cons_of_ne_nil hne
  have hw1 : pw e.q 1 ≤ (b.ups.headD 0 : ℝ) := by
    have h1 : pw e.q 1 = scalarWeight (e.q : ℝ) := by
      rw [primeWeight_eq_scalar_div (j := 1) (by norm_num)]
      simp
    have hlo4 : (b.lo : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by exact_mod_cast h4)
    have hq4 : (e.q : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by exact_mod_cast h4.trans hlo)
    have h0 := hups 0 (by simp [hus])
    rw [hus] at h0 ⊢
    simp only [add_zero, pow_one, List.getD_cons_zero, List.headD_cons] at h0 ⊢
    rw [h1]
    exact (scalarWeight_antitoneOn hlo4 hq4 (by exact_mod_cast hlo)).trans h0
  have hrest : restBudget X pw e ≤ (expSum X e.q e.k e.c b.ups 1 : ℝ) := by
    rw [restBudget, exponents_eq_Ico (by omega) hlo hX, sum_filter]
    exact expSum_ge h4 hlo b.ups 1 le_rfl hups
  rw [budget, entryBound]
  push_cast
  have := mul_le_mul_of_nonneg_left hw1 (by positivity : (0 : ℝ) ≤ 3 * e.nb)
  linarith

theorem budget_eq_zero {X : ℕ} {w : ℕ → ℕ → ℝ} {e : Entry} (h : e.k = 0 ∧ e.nb = 0) :
    budget X w e = 0 := by
  simp [budget, restBudget, credTerm, h.1, h.2]

theorem binContrib_ge {X : ℕ} {b : WBin} (hb : b.Valid X) {e : Entry} {v : ℚ}
    (h : binContrib X b e = some v) : budget X pw e ≤ v := by
  unfold binContrib at h
  split_ifs at h with hc
  cases h
  exact budget_le_entryBound hb hc.2.1

theorem fallback_ge {X : ℕ} {bins : List WBin} (hb : ∀ b ∈ bins, b.Valid X) {e : Entry} {v : ℚ}
    (h : fallback X bins e = some v) : budget X pw e ≤ v := by
  unfold fallback at h
  split at h
  · next b hfind => exact binContrib_ge (hb b (List.mem_of_find?_eq_some hfind)) h
  · cases h

theorem optAdd_eq_some {a b : Option ℚ} {v : ℚ} (h : optAdd a b = some v) :
    ∃ x y, a = some x ∧ b = some y ∧ v = x + y := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp [optAdd] at h
  exact ⟨x, y, rfl, rfl, h.symm⟩

theorem totalAux_ge {X : ℕ} {bins : List WBin} (hb : ∀ b ∈ bins, b.Valid X) :
    ∀ (es : List Entry) (rem : List WBin) (v : ℚ), (∀ b ∈ rem, b.Valid X) →
      totalAux X bins rem es = some v → (es.map (budget X pw)).sum ≤ v
  | [], _, v, _, h => by
    simp only [totalAux, Option.some.injEq] at h
    subst h
    simp
  | e :: es, rem, v, hrem, h => by
    rw [List.map_cons, List.sum_cons]
    rw [totalAux] at h
    split_ifs at h with hz
    · rw [budget_eq_zero hz, zero_add]
      exact totalAux_ge hb es rem v hrem h
    · have hdrop : ∀ b ∈ rem.dropWhile (fun b => decide (b.hi < e.q)), b.Valid X :=
        fun b h' => hrem b ((List.dropWhile_suffix _).subset h')
      split at h
      · next b rest heq =>
        rw [heq] at hdrop
        split_ifs at h
        · obtain ⟨x, y, hx, hy, rfl⟩ := optAdd_eq_some h
          push_cast
          exact add_le_add (binContrib_ge (hdrop b List.mem_cons_self) hx)
            (totalAux_ge hb es (b :: rest) y hdrop hy)
        · obtain ⟨x, y, hx, hy, rfl⟩ := optAdd_eq_some h
          push_cast
          exact add_le_add (fallback_ge hb hx) (totalAux_ge hb es rem y hrem hy)
      · obtain ⟨x, y, hx, hy, rfl⟩ := optAdd_eq_some h
        push_cast
        exact add_le_add (fallback_ge hb hx) (totalAux_ge hb es rem y hrem hy)

theorem le_of_totalCheck {X : ℕ} {bins : List WBin} (hb : ∀ b ∈ bins, b.Valid X)
    {es : List Entry} {T : ℚ} (h : totalCheck X bins es T = true) :
    (es.map (budget X pw)).sum ≤ T := by
  unfold totalCheck at h
  split at h
  · next v hv =>
    have hvT : (v : ℝ) ≤ T := by exact_mod_cast of_decide_eq_true h
    exact (totalAux_ge hb es bins v hb hv).trans hvT
  · cases h

/-- **Exact slice bound (B118).** Let `13 ≤ A ≤ B ≤ X`. Suppose the records cover list (i)
(`hrange`), the prime-power list is sound and complete (`hpp`), every record passes the checker
(`hrecs`), the weight bins are valid, and the walk returns at most `T`. Then for every class
character `χ` of the degree-25 field, the signed loss of the slice `(A, B]` of B91's tail for the
B15 weight is at most `T`. -/
theorem neg_sliceSum_le {X A B : ℕ} (h13 : 13 ≤ A) (hBX : B ≤ X)
    (recs : List (ℕ × TailRecord)) (pps : List (ℕ × ℕ × ℕ))
    (hrange : recs.map Prod.fst = rangeList A B) (hpp : ppChecked A B pps = true)
    (hrecs : recs.all (recChecked pps) = true)
    (bins : List WBin) (hbins : ∀ b ∈ bins, b.Valid X) {T : ℚ}
    (hT : totalCheck X bins (entries recs pps) T = true)
    (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) :
    -sliceSum X (primeWeight b15Width) A B χ ≤ T :=
  (neg_sliceSum_le_budget h13 hBX recs pps hrange hpp hrecs _ (primeWeight_nonneg _) χ).trans
    (le_of_totalCheck hbins hT)

/-- **Composition with the tail above `B`.** -/
theorem neg_signedTail_le {X A B : ℕ} (h13 : 13 ≤ A) (hAB : A ≤ B) (hBX : B ≤ X)
    (recs : List (ℕ × TailRecord)) (pps : List (ℕ × ℕ × ℕ))
    (hrange : recs.map Prod.fst = rangeList A B) (hpp : ppChecked A B pps = true)
    (hrecs : recs.all (recChecked pps) = true)
    (bins : List WBin) (hbins : ∀ b ∈ bins, b.Valid X) {T : ℚ}
    (hT : totalCheck X bins (entries recs pps) T = true)
    (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) {R : ℝ}
    (hR : -signedTail X (primeWeight b15Width) B χ ≤ R) :
    -signedTail X (primeWeight b15Width) A χ ≤ T + R :=
  neg_signedTail_le_of_slice hAB _ χ
    (neg_sliceSum_le h13 hBX recs pps hrange hpp hrecs bins hbins hT χ) hR

end Rational

/-! ## Small samples

Records from PARI/GP (`polrootsmod` of `G` modulo each prime), weight endpoints from
`attempts/beal/c3/codex/b12/weight_enclosures.py`.

* `Sample`, the slice `(150000, 150200]`: ten records, six root records (150041, 150061 and
  150151 are `≡ 1 mod 5`, with zero, one and one passing Vieta root; 150083, 150107 and 150193
  are `≢ 1 mod 5`) and four coprime splits. No prime power lies in the window, so `pps = []`, and
  the completeness check runs the trial-division enumeration over `p ≤ 387`. Two weight bins,
  each with endpoints at `lo` and `lo²`.
* `SamplePower`, `(157500, 157700]`: contains `157609 = 397²` (`≡ 1 mod 11`, coprime to 30030), a
  `power` record, which the root records must avoid.
* `SampleWalk`, `(161000, 161100]`: contains `161051 = 11⁵`, an entry of list (ii). -/

namespace Sample

def recs : List (ℕ × TailRecord) := [
  (150019, .split 41),
  (150041, .roots 2193 14124 43102 100979 139678 0),
  (150061, .roots 10884 14882 29933 30041 64315 5),
  (150083, .roots 43195 69600 98846 105170 133432 5),
  (150107, .roots 56484 60230 80221 126404 126976 5),
  (150127, .split 17),
  (150149, .split 53),
  (150151, .roots 25898 30814 40594 81088 121902 5),
  (150173, .split 263),
  (150193, .roots 7686 61928 116050 117731 147178 5)]

def pps : List (ℕ × ℕ × ℕ) := []

def certs : List WBinCert :=
  [ ⟨⟨150001, 150100, [(61592943144367/1000000000000000000), (81/25000000000000000)]⟩,
      [((30796471312521/500000000000000000), ⟨17, (2383679447/200000000), (2979599311/250000000), (60391531/20000000)⟩), ((3229/1000000000000000000), ⟨34, (2383679447/100000000), (2979599311/125000000), (60391531/10000000)⟩)]⟩,
    ⟨⟨150101, 150200, [(61542883909323/1000000000000000000), (803/250000000000000000)]⟩,
      [((61542882600217/1000000000000000000), ⟨17, (476762547/40000000), (2979765921/250000000), (301974539/100000000)⟩), ((3203/1000000000000000000), ⟨34, (476762547/20000000), (2979765921/125000000), (603949079/100000000)⟩)]⟩ ]

theorem range_ok : recs.map Prod.fst = rangeList 150000 150200 := by decide +kernel

theorem pps_ok : ppChecked 150000 150200 pps = true := by decide +kernel

theorem recs_ok : recs.all (recChecked pps) = true := by decide +kernel

theorem certs_ok : certs.all (WBinCert.checked 58952625459) = true := by decide +kernel

theorem total_ok : totalCheck 58952625459 (certs.map WBinCert.bin) (entries recs pps)
    (12928011/10000000000) = true := by decide +kernel

theorem neg_sliceSum_le_sample (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) :
    -sliceSum 58952625459 (primeWeight b15Width) 150000 150200 χ ≤ ((12928011/10000000000 : ℚ) : ℝ) :=
  neg_sliceSum_le (by norm_num) (by norm_num) recs pps range_ok pps_ok recs_ok _
    (valid_of_all certs_ok) total_ok χ

end Sample


namespace SamplePower

def recs : List (ℕ × TailRecord) := [
  (157519, .roots 15445 16756 50205 115560 117066 5),
  (157541, .split 257),
  (157543, .roots 15384 65377 71232 74152 88935 5),
  (157607, .split 17),
  (157609, .power 397 2),
  (157631, .split 283),
  (157673, .split 29),
  (157697, .split 31)]

def pps : List (ℕ × ℕ × ℕ) := [(157609, 397, 2)]

def certs : List WBinCert :=
  [ ⟨⟨157501, 157700, [(58030525807441/1000000000000000000), (1733/1000000000000000000)]⟩,
      [((5803052465789/100000000000000000), ⟨17, (5983593541/500000000), (11967187091/1000000000), (151596883/50000000)⟩), ((431/250000000000000000), ⟨34, (5983593541/250000000), (11967187091/500000000), (606387533/100000000)⟩)]⟩ ]

theorem range_ok : recs.map Prod.fst = rangeList 157500 157700 := by decide +kernel

theorem pps_ok : ppChecked 157500 157700 pps = true := by decide +kernel

theorem recs_ok : recs.all (recChecked pps) = true := by decide +kernel

theorem certs_ok : certs.all (WBinCert.checked 58952625459) = true := by decide +kernel

theorem total_ok : totalCheck 58952625459 (certs.map WBinCert.bin) (entries recs pps)
    (3191679/2500000000) = true := by decide +kernel

theorem neg_sliceSum_le_sample (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) :
    -sliceSum 58952625459 (primeWeight b15Width) 157500 157700 χ ≤ ((3191679/2500000000 : ℚ) : ℝ) :=
  neg_sliceSum_le (by norm_num) (by norm_num) recs pps range_ok pps_ok recs_ok _
    (valid_of_all certs_ok) total_ok χ

end SamplePower


namespace SampleWalk

def recs : List (ℕ × TailRecord) := [
  (161017, .roots 6847 47126 73146 97022 97887 5),
  (161039, .roots 60141 83319 98869 119091 121691 5),
  (161041, .split 17)]

def pps : List (ℕ × ℕ × ℕ) := [(161051, 11, 5)]

def certs : List WBinCert :=
  [ ⟨⟨161001, 161100, [(56491810999861/1000000000000000000), (321/250000000000000000)]⟩,
      [((56491810332483/1000000000000000000), ⟨17, (239783317/20000000), (599458293/50000000), (18984413/6250000)⟩), ((1273/1000000000000000000), ⟨34, (23978331701/1000000000), (23978331719/1000000000), (18984413/3125000)⟩)]⟩ ]

theorem range_ok : recs.map Prod.fst = rangeList 161000 161100 := by decide +kernel

theorem pps_ok : ppChecked 161000 161100 pps = true := by decide +kernel

theorem recs_ok : recs.all (recChecked pps) = true := by decide +kernel

theorem certs_ok : certs.all (WBinCert.checked 58952625459) = true := by decide +kernel

theorem total_ok : totalCheck 58952625459 (certs.map WBinCert.bin) (entries recs pps)
    (2118443/2500000000) = true := by decide +kernel

theorem neg_sliceSum_le_sample (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) :
    -sliceSum 58952625459 (primeWeight b15Width) 161000 161100 χ ≤ ((2118443/2500000000 : ℚ) : ℝ) :=
  neg_sliceSum_le (by norm_num) (by norm_num) recs pps range_ok pps_ok recs_ok _
    (valid_of_all certs_ok) total_ok χ

end SampleWalk


end Proofs.Beal.ElevenTailExact
