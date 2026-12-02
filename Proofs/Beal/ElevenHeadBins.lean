module

public import Proofs.Beal.ElevenHeadSum
public import Proofs.Beal.ElevenWeilWeightBounds

/-! # Rational head lower bounds from binned prime counts (B114)

For the B15 weight `w = primeWeight b15Width`, each height-one prime of norm `q` contributes
`unsignedTerm X w q = Σ_{j ≥ 1, q^j ≤ X} scalarWeight (q^j) / j` to the head sum. This file turns
a list of counts `(q, k)` into a rational lower bound for the head sum, using a few verified
endpoint values of `scalarWeight`.

A bin `[lo, hi]` with `4 ≤ lo` carries rationals `L1 ≤ scalarWeight hi` and
`L2 ≤ scalarWeight (hi^2)`. Since `scalarWeight` decreases on `[4, ∞)`, every norm `q ∈ [lo, hi]`
with `q ≤ X` satisfies `L1 ≤ unsignedTerm X w q`, and `L1 + L2/2 ≤ unsignedTerm X w q` when also
`q^2 ≤ X`; the terms `j ≥ 3` are dropped since they are nonnegative (`binLower_le`).

`total X bins cs` walks the count list once, carrying a suffix of the bin list, so that sorted
counts and sorted bins cost one pass. A count below the current bin falls back to a search of the
whole bin list, and a count in no bin contributes `0`. The function only computes over `ℕ` and
`ℚ`, so `decide +kernel` evaluates `T ≤ total X bins cs` for a literal `T`. The real-valued
endpoint facts are a separate hypothesis `∀ b ∈ bins, b.Valid`; `BinCert.sound` discharges them
from `Endpoint.checked`, in chunks if needed (`valid_of_all`).

Main results: `total_le_headSum` and `le_headSum_of_le_total`.
-/

@[expose] public section

namespace Proofs.Beal.ElevenHeadBins

open NumberField IsDedekindDomain Finset ElevenWeilInterface ElevenHeadSum ElevenWeilPrimeWeight
open ElevenWeilWeightBounds ElevenWeilShape ElevenWeilAutocorrelation

set_option Elab.async false

/-- The scalar weight is nonnegative at every natural number. -/
theorem scalarWeight_natCast_nonneg (n : ℕ) : 0 ≤ scalarWeight (n : ℝ) := by
  unfold scalarWeight
  have := Real.log_natCast_nonneg n
  have := normalizedKernel_nonneg (Real.log n / b15Width)
  positivity

/-- A bin of norms `[lo, hi]` with rational lower bounds for `scalarWeight` at `hi` and `hi^2`. -/
structure Bin where
  lo : ℕ
  hi : ℕ
  L1 : ℚ
  L2 : ℚ
deriving DecidableEq, Repr

/-- The endpoint facts a bin needs. Use `L2 = 0` to skip the square term. -/
def Bin.Valid (b : Bin) : Prop :=
  (b.L1 : ℝ) ≤ scalarWeight (b.hi : ℝ) ∧ (b.L2 : ℝ) ≤ scalarWeight ((b.hi ^ 2 : ℕ) : ℝ)

/-- The lower bound a bin gives for one prime of norm `q`. -/
def binLower (X : ℕ) (b : Bin) (q : ℕ) : ℚ :=
  b.L1 + if q ^ 2 ≤ X then b.L2 / 2 else 0

/-- The contribution of a count `(q, k)` placed in bin `b`, or `0` if `q` is not in the bin. -/
def contrib (X : ℕ) (b : Bin) (q k : ℕ) : ℚ :=
  if 4 ≤ b.lo ∧ b.lo ≤ q ∧ q ≤ b.hi then (k : ℚ) * binLower X b q else 0

/-- Search the whole bin list for a bin containing `q`. -/
def fallback (X : ℕ) (bins : List Bin) (q k : ℕ) : ℚ :=
  match bins.find? (fun b => decide (b.lo ≤ q ∧ q ≤ b.hi)) with
  | some b => contrib X b q k
  | none => 0

/-- One pass over the counts. `rem` is the current suffix of the bin list. -/
def totalAux (X : ℕ) (bins : List Bin) : List Bin → List (ℕ × ℕ) → ℚ
  | _, [] => 0
  | rem, c :: cs =>
    match rem.dropWhile (fun b => decide (b.hi < c.1)) with
    | b :: rest =>
      if b.lo ≤ c.1 then contrib X b c.1 c.2 + totalAux X bins (b :: rest) cs
      else fallback X bins c.1 c.2 + totalAux X bins rem cs
    | [] => fallback X bins c.1 c.2 + totalAux X bins rem cs

/-- The rational head lower bound of the counts `cs` in the bins `bins`. -/
def total (X : ℕ) (bins : List Bin) (cs : List (ℕ × ℕ)) : ℚ := totalAux X bins bins cs

/-- **Per-prime bound.** A norm `q ∈ [lo, hi]` with `q ≤ X` has
`binLower X b q ≤ unsignedTerm X w q`. -/
theorem binLower_le {X : ℕ} {b : Bin} (hb : b.Valid) {q : ℕ} (h4 : 4 ≤ b.lo) (hlo : b.lo ≤ q)
    (hhi : q ≤ b.hi) (hqX : q ≤ X) :
    ((binLower X b q : ℚ) : ℝ) ≤ unsignedTerm X (primeWeight b15Width) q := by
  have hq2 : 2 ≤ q := by omega
  have hw := primeWeight_nonneg b15Width q
  have h1 : primeWeight b15Width q 1 = scalarWeight (q : ℝ) := by
    rw [primeWeight_eq_scalar_div (by norm_num)]
    simp
  have hq4 : (q : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by exact_mod_cast h4.trans hlo)
  have hhi4 : (b.hi : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by exact_mod_cast (h4.trans hlo).trans hhi)
  have hA : (b.L1 : ℝ) ≤ primeWeight b15Width q 1 := by
    rw [h1]
    exact hb.1.trans (scalarWeight_antitoneOn hq4 hhi4 (by exact_mod_cast hhi))
  have hmem1 : 1 ∈ exponents X q := (mem_exponents_of_two_le hq2).mpr ⟨le_rfl, by simpa using hqX⟩
  unfold binLower
  split_ifs with hsq
  · have hmem2 : 2 ∈ exponents X q := (mem_exponents_of_two_le hq2).mpr ⟨by norm_num, hsq⟩
    have h2 : primeWeight b15Width q 2 = scalarWeight ((q ^ 2 : ℕ) : ℝ) / 2 := by
      rw [primeWeight_eq_scalar_div (by norm_num)]
      norm_num
    have hsq4 : ((q ^ 2 : ℕ) : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by
      have : 4 ≤ q ^ 2 := by nlinarith
      exact_mod_cast this)
    have hhi24 : ((b.hi ^ 2 : ℕ) : ℝ) ∈ Set.Ici 4 := Set.mem_Ici.mpr (by
      have : 4 ≤ b.hi ^ 2 := by nlinarith
      exact_mod_cast this)
    have hB : (b.L2 : ℝ) / 2 ≤ primeWeight b15Width q 2 := by
      rw [h2]
      have := hb.2.trans (scalarWeight_antitoneOn hsq4 hhi24
        (by exact_mod_cast Nat.pow_le_pow_left hhi 2))
      linarith
    have hsub : ({1, 2} : Finset ℕ) ⊆ exponents X q := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hmem1
      · exact hmem2
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hw j)
    rw [Finset.sum_pair (by norm_num)] at hsum
    unfold unsignedTerm
    push_cast
    linarith
  · have hsum := Finset.single_le_sum (fun j _ => hw j) hmem1
    unfold unsignedTerm
    push_cast
    linarith

theorem contrib_le {X : ℕ} {b : Bin} (hb : b.Valid) {q : ℕ} (k : ℕ) (hqX : q ≤ X) :
    ((contrib X b q k : ℚ) : ℝ) ≤ (k : ℝ) * unsignedTerm X (primeWeight b15Width) q := by
  unfold contrib
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_left (binLower_le hb h.1 h.2.1 h.2.2 hqX) (Nat.cast_nonneg k)
  · simpa using mul_nonneg (Nat.cast_nonneg k)
      (unsignedTerm_nonneg (primeWeight_nonneg b15Width) X q)

theorem fallback_le {X : ℕ} {bins : List Bin} (hb : ∀ b ∈ bins, b.Valid) {q : ℕ} (k : ℕ)
    (hqX : q ≤ X) :
    ((fallback X bins q k : ℚ) : ℝ) ≤ (k : ℝ) * unsignedTerm X (primeWeight b15Width) q := by
  unfold fallback
  split
  · next b hfind => exact contrib_le (hb b (List.mem_of_find?_eq_some hfind)) k hqX
  · simpa using mul_nonneg (Nat.cast_nonneg k)
      (unsignedTerm_nonneg (primeWeight_nonneg b15Width) X q)

theorem totalAux_le {X : ℕ} {bins : List Bin} (hb : ∀ b ∈ bins, b.Valid) :
    ∀ (cs : List (ℕ × ℕ)) (rem : List Bin), (∀ b ∈ rem, b.Valid) → (∀ c ∈ cs, c.1 ≤ X) →
      ((totalAux X bins rem cs : ℚ) : ℝ) ≤
        (cs.map fun c => (c.2 : ℝ) * unsignedTerm X (primeWeight b15Width) c.1).sum
  | [], _, _, _ => by simp [totalAux]
  | c :: cs, rem, hrem, hcs => by
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ c ∈ cs, c.1 ≤ X := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
    have ihrem := totalAux_le hb cs rem hrem hcs'
    have hdrop : ∀ b ∈ rem.dropWhile (fun b => decide (b.hi < c.1)), b.Valid :=
      fun b h => hrem b ((List.dropWhile_suffix _).subset h)
    rw [List.map_cons, List.sum_cons, totalAux]
    split
    · next b rest heq =>
      rw [heq] at hdrop
      split_ifs
      · push_cast
        exact add_le_add (contrib_le (hdrop b List.mem_cons_self) c.2 hc)
          (totalAux_le hb cs (b :: rest) hdrop hcs')
      · push_cast
        exact add_le_add (fallback_le hb c.2 hc) ihrem
    · push_cast
      exact add_le_add (fallback_le hb c.2 hc) ihrem

/-- **Binned head bound.** For valid bins, `Y ≤ X`, and counts `(q, k)` with distinct norms
`q ≤ Y` each carrying at least `k` primes of norm `q`, the rational total is at most the head
sum of the B15 weight. -/
theorem total_le_headSum {L : Type*} [Field L] [NumberField L] {X Y : ℕ} (hY : Y ≤ X)
    (bins : List Bin) (hb : ∀ b ∈ bins, b.Valid)
    (cs : List (ℕ × ℕ)) (hnd : (cs.map Prod.fst).Nodup)
    (hcs : ∀ c ∈ cs, c.1 ≤ Y ∧ HasPrimes L c.1 c.2) :
    ((total X bins cs : ℚ) : ℝ) ≤ headSum L X (primeWeight b15Width) Y :=
  (totalAux_le hb cs bins hb (fun c h => (hcs c h).1.trans hY)).trans
    (sum_le_headSum (primeWeight_nonneg b15Width) hY cs hnd hcs)

/-- The same bound for any rational `T ≤ total X bins cs`; the inequality `hT` is meant to be
closed by `decide +kernel`. -/
theorem le_headSum_of_le_total {L : Type*} [Field L] [NumberField L] {X Y : ℕ} (hY : Y ≤ X)
    (bins : List Bin) (hb : ∀ b ∈ bins, b.Valid)
    (cs : List (ℕ × ℕ)) (hnd : (cs.map Prod.fst).Nodup)
    (hcs : ∀ c ∈ cs, c.1 ≤ Y ∧ HasPrimes L c.1 c.2) {T : ℚ} (hT : T ≤ total X bins cs) :
    (T : ℝ) ≤ headSum L X (primeWeight b15Width) Y :=
  (by exact_mod_cast hT : (T : ℝ) ≤ (total X bins cs : ℚ)).trans
    (total_le_headSum hY bins hb cs hnd hcs)

/-! ## Discharging bin facts from endpoint certificates -/

/-- A bin with its endpoint certificates: the B105 record at `hi`, and either the record at
`hi^2` or `none` (then `L2 ≤ 0` is required). The upper values are only checked, not used. -/
structure BinCert where
  bin : Bin
  up1 : ℚ
  r1 : Endpoint
  two : Option (ℚ × Endpoint)

def BinCert.checked (c : BinCert) : Bool :=
  Endpoint.checked c.bin.hi c.bin.L1 c.up1 c.r1 &&
    match c.two with
    | none => decide (c.bin.L2 ≤ 0)
    | some (u, r) => Endpoint.checked (c.bin.hi ^ 2) c.bin.L2 u r

theorem BinCert.sound {c : BinCert} (h : c.checked = true) : c.bin.Valid := by
  unfold BinCert.checked at h
  rw [Bool.and_eq_true] at h
  refine ⟨(Endpoint.sound h.1).1, ?_⟩
  obtain ⟨-, h2⟩ := h
  revert h2
  rcases c.two with _ | ⟨u, r⟩
  · intro h2
    have : (c.bin.L2 : ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true h2
    exact this.trans (scalarWeight_natCast_nonneg _)
  · intro h2
    exact (Endpoint.sound h2).1

/-- Checked certificates give valid bins. Split a long list with `List.all_append`. -/
theorem valid_of_all {cs : List BinCert} (h : cs.all BinCert.checked = true) :
    ∀ b ∈ cs.map BinCert.bin, b.Valid := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact BinCert.sound (List.all_eq_true.mp h c hc)

/-! ## A small sample

Two bins, `[11, 11]` and `[23, 32]`, with the j=2 term, so four endpoints: `11`, `121`, `32` and
`1024` (from `attempts/beal/c3/codex/b12/weight_enclosures.py`). The counts are listed out of
order, `(11, 5)` last, so the fallback search is exercised. -/

namespace Sample

/-- The certified bins. -/
def certs : List BinCert :=
  [ ⟨⟨11, 11, 187891897289090003/250000000000000000, 122738673764025193/1000000000000000000⟩,
      375783795253020257/500000000000000000,
      ⟨3, 299736909/125000000, 1198947637/500000000, 12150339/20000000⟩,
      some (122738674311518771/1000000000000000000,
        ⟨6, 4795790543/1000000000, 599473819/125000000, 12150339/10000000⟩)⟩,
    ⟨⟨23, 32, 369302033470814511/1000000000000000000, 4006813266661307/250000000000000000⟩,
      73860407012287883/200000000000000000,
      ⟨5, 3465735901/1000000000, 108304247/31250000, 87805891/100000000⟩,
      some (1001703325183641/62500000000000000,
        ⟨10, 6931471803/1000000000, 108304247/15625000, 175611781/100000000⟩)⟩ ]

theorem certs_checked : certs.all BinCert.checked = true := by decide +kernel

/-- The sample counts: the five primes of norm `23`, the prime of norm `32`, and the five
primes of norm `11`. -/
def counts : List (ℕ × ℕ) := [(23, 5), (32, 1), (11, 5)]

theorem total_ge : (632857859/100000000 : ℚ) ≤ total 58952625459 (certs.map BinCert.bin) counts := by
  decide +kernel

/-- **Sample head bound.** `6.32857859 ≤ headSum` for `X = 58952625459` and `Y = 150000`. -/
theorem headSum_ge :
    ((632857859/100000000 : ℚ) : ℝ) ≤
      headSum ElevenSelmerField 58952625459 (primeWeight b15Width) 150000 :=
  le_headSum_of_le_total (by norm_num) _ (valid_of_all certs_checked) counts (by decide) (by
    intro c hc
    simp only [counts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨by norm_num, hasPrimes_twentyThree⟩
    · exact ⟨by norm_num, hasPrimes_two⟩
    · exact ⟨by norm_num, hasPrimes_eleven⟩) total_ge

end Sample

end Proofs.Beal.ElevenHeadBins
