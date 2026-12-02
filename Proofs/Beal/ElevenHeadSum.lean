module

public import Proofs.Beal.ElevenWeilInterface
public import Proofs.Beal.ElevenResidueTags
public import Proofs.Beal.ElevenBoundedPrimeFamily

/-! # A lower bound for the head sum from explicit prime families (B83(a))

The head sum `headSum L X w Y` of `ElevenWeilInterface` runs over all height-one primes of norm
at most `Y` (and at most `X`). For a nonnegative weight it is bounded below by any sub-sum. This
file proves the bound for sub-sums given by a list of pairs `(q, k)` with distinct norms `q ≤ Y`,
where for each pair there are at least `k` distinct primes of norm `q`:

  `Σ_{(q, k)} k · unsignedTerm X w q ≤ headSum L X w Y`.

The weight `w` stays abstract. For the degree-25 field three sources of such families are given:
1. degree-one tag primes at a good prime `p`, one for each checked root of `F` modulo `p`;
2. the five primes of norm `11`;
3. the prime of norm `32` above `2`.
-/

@[expose] public section

namespace Proofs.Beal.ElevenHeadSum

open NumberField IsDedekindDomain Finset Polynomial ElevenWeilInterface ElevenResidueTags
open scoped NumberField

section General

variable {L : Type*} [Field L] [NumberField L]

variable (L) in
/-- There are at least `k` distinct height-one primes of norm `q`. -/
def HasPrimes (q k : ℕ) : Prop :=
  ∃ s : Finset (HeightOneSpectrum (𝓞 L)), k ≤ s.card ∧ ∀ v ∈ s, primeNorm v = q

theorem HasPrimes.mono {q k k' : ℕ} (h : HasPrimes L q k) (hk : k' ≤ k) : HasPrimes L q k' :=
  let ⟨s, hs, hn⟩ := h
  ⟨s, hk.trans hs, hn⟩

theorem unsignedTerm_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ q j, 0 ≤ w q j) (X q : ℕ) :
    0 ≤ unsignedTerm X w q :=
  Finset.sum_nonneg fun j _ => hw q j

/-- A finite set of nonzero prime ideals of absolute norm `q ≠ 0` gives that many primes. -/
theorem hasPrimes_of_ideals (S : Finset (Ideal (𝓞 L))) {q : ℕ} (hq : q ≠ 0)
    (hS : ∀ P ∈ S, P.IsPrime ∧ P.absNorm = q) : HasPrimes L q S.card := by
  classical
  let f : S → HeightOneSpectrum (𝓞 L) := fun P =>
    { asIdeal := P.1
      isPrime := (hS P.1 P.2).1
      ne_bot := fun h => hq (by rw [← (hS P.1 P.2).2, h, Ideal.absNorm_bot]) }
  refine ⟨S.attach.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _
      (fun a b h => Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)), Finset.card_attach]
  · intro v hv
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.mp hv
    exact (hS P.1 P.2).2

/-- The list sum is bounded by the head sum restricted to the listed norms. -/
theorem sum_le_filter_sum {w : ℕ → ℕ → ℝ} (hw : ∀ q j, 0 ≤ w q j) {X Y : ℕ} (hY : Y ≤ X) :
    ∀ cs : List (ℕ × ℕ), (cs.map Prod.fst).Nodup → (∀ c ∈ cs, c.1 ≤ Y ∧ HasPrimes L c.1 c.2) →
      (cs.map fun c => (c.2 : ℝ) * unsignedTerm X w c.1).sum ≤
        ∑ v ∈ ((primesUpTo L X).filter (fun v => primeNorm v ≤ Y)).filter
          (fun v => primeNorm v ∈ cs.map Prod.fst), unsignedTerm X w (primeNorm v)
  | [], _, _ => by simp
  | (q, k) :: rest, hnd, hcs => by
    classical
    set H := (primesUpTo L X).filter (fun v => primeNorm v ≤ Y)
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_le_filter_sum hw hY rest hnd.2
      (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
    obtain ⟨hqY, s, hks, hs⟩ := hcs (q, k) List.mem_cons_self
    have hsplit : H.filter (fun v => primeNorm v ∈ ((q, k) :: rest).map Prod.fst) =
        H.filter (fun v => primeNorm v = q) ∪
          H.filter (fun v => primeNorm v ∈ rest.map Prod.fst) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, List.map_cons, List.mem_cons]
      tauto
    have hdisj : Disjoint (H.filter (fun v => primeNorm v = q))
        (H.filter (fun v => primeNorm v ∈ rest.map Prod.fst)) := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      exact hnd.1 (h1 ▸ h2)
    have hsub : s ⊆ H.filter (fun v => primeNorm v = q) := by
      intro v hv
      have hv' := hs v hv
      simp [H, hv', hqY, hqY.trans hY]
    have hq : ∑ v ∈ H.filter (fun v => primeNorm v = q), unsignedTerm X w (primeNorm v) =
        (H.filter (fun v => primeNorm v = q)).card * unsignedTerm X w q := by
      rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, Finset.sum_union hdisj, hq, List.map_cons, List.sum_cons]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (unsignedTerm_nonneg hw X q)) ih
    exact_mod_cast hks.trans (Finset.card_le_card hsub)

/-- **Head lower bound.** For a nonnegative weight, `Y ≤ X`, and pairs `(q, k)` with distinct
norms `q ≤ Y` each carrying at least `k` primes of norm `q`, the weighted count is at most the
head sum. -/
theorem sum_le_headSum {w : ℕ → ℕ → ℝ} (hw : ∀ q j, 0 ≤ w q j) {X Y : ℕ} (hY : Y ≤ X)
    (cs : List (ℕ × ℕ)) (hnd : (cs.map Prod.fst).Nodup)
    (hcs : ∀ c ∈ cs, c.1 ≤ Y ∧ HasPrimes L c.1 c.2) :
    (cs.map fun c => (c.2 : ℝ) * unsignedTerm X w c.1).sum ≤ headSum L X w Y :=
  (sum_le_filter_sum hw hY cs hnd hcs).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => unsignedTerm_nonneg hw _ _))

end General

/-! ## Prime families in the degree-25 field -/

local notation "O" => 𝓞 ElevenSelmerField

/-- A prime `p` not dividing `14080 = 2^8 · 5 · 11` is good. -/
theorem good_of_not_dvd {p : ℕ} (h : ¬ p ∣ 14080) : (14080 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
  exact h

/-- The checks on a list of head roots at `p`: each is a root of `F` modulo `p`, and they are
pairwise distinct modulo `p`. -/
def headTagsChecked (p : ℕ) (rs : List ℤ) : Bool :=
  rs.all (rootChecked p) && decide ((rs.map (· % (p : ℤ))).Nodup)

/-- **Degree-one bridge.** Checked roots at a good prime `p` give that many primes of norm `p`. -/
theorem hasPrimes_of_tags {p : ℕ} [Fact p.Prime] (hp : (14080 : ZMod p) ≠ 0) (rs : List ℤ)
    (h : headTagsChecked p rs = true) : HasPrimes ElevenSelmerField p rs.length := by
  classical
  simp only [headTagsChecked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hroot, hnd⟩ := h
  let g : ℤ → Ideal O := fun r => tagIdeal hp (r : ZMod p)
  have hinj : ∀ x ∈ rs, ∀ y ∈ rs,
      g x = g y → x = y := by
    intro x hx y hy hxy
    have hc := tagIdeal_injective hp (rootChecked_sound (hroot x hx))
      (rootChecked_sound (hroot y hy)) hxy
    rw [ZMod.intCast_eq_intCast_iff'] at hc
    exact List.inj_on_of_nodup_map hnd hx hy hc
  have hnd' : (rs.map g).Nodup :=
    (hnd.of_map _).map_on hinj
  have hP := hasPrimes_of_ideals (L := ElevenSelmerField)
    (rs.map g).toFinset (Fact.out : p.Prime).ne_zero (by
      intro P hP
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP)
      have h0 := rootChecked_sound (hroot r hr)
      exact ⟨(tagIdeal_isMaximal hp h0).isPrime, absNorm_tagIdeal hp h0⟩)
  rwa [List.toFinset_card_of_nodup hnd', List.length_map] at hP

/-- **The prime eleven.** There are five primes of norm `11`. -/
theorem hasPrimes_eleven : HasPrimes ElevenSelmerField 11 5 := by
  classical
  have hfin : (Ideal.primesOver (Ideal.span {(11 : ℤ)}) O).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [elevenSelmer_ncard_primesOver_eleven]; decide)
  have hP := hasPrimes_of_ideals (L := ElevenSelmerField) (q := 11) hfin.toFinset (by decide) (by
    intro P hP
    have hm := hfin.mem_toFinset.mp hP
    exact ⟨hm.1, elevenSelmer_absNorm_of_mem_primesOver_eleven P hm⟩)
  rwa [← Set.ncard_eq_toFinset_card _ hfin, elevenSelmer_ncard_primesOver_eleven] at hP

/-- **The prime two.** There is a prime of norm `32`. -/
theorem hasPrimes_two : HasPrimes ElevenSelmerField 32 1 := by
  have hP := hasPrimes_of_ideals (L := ElevenSelmerField) (q := 32) {elevenDyadicPrime} (by decide) (by
    intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    exact ⟨elevenDyadicPrime_isMaximal.isPrime, elevenDyadicPrime_norm⟩)
  rwa [Finset.card_singleton] at hP

/-- The five tag primes of norm `23`, through the degree-one bridge. -/
theorem hasPrimes_twentyThree : HasPrimes ElevenSelmerField 23 5 :=
  hasPrimes_of_tags (p := 23) (good_of_not_dvd (by decide)) [4, 9, 10, 20, 21] (by decide +kernel)

/-- A sample head bound from the three bridges: the primes of norm `11`, `23` and `32`. -/
theorem eleven_headSum_sample {w : ℕ → ℕ → ℝ} (hw : ∀ q j, 0 ≤ w q j) {X Y : ℕ}
    (hY : Y ≤ X) (h32 : 32 ≤ Y) :
    5 * unsignedTerm X w 11 + 5 * unsignedTerm X w 23 + 1 * unsignedTerm X w 32 ≤
      headSum ElevenSelmerField X w Y := by
  have h := sum_le_headSum (L := ElevenSelmerField) hw hY [(11, 5), (23, 5), (32, 1)]
    (by decide) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨by omega, hasPrimes_eleven⟩
      · exact ⟨by omega, hasPrimes_twentyThree⟩
      · exact ⟨h32, hasPrimes_two⟩)
  simpa [add_assoc] using h

end Proofs.Beal.ElevenHeadSum
