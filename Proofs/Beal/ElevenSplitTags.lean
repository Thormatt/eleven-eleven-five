module

public import Proofs.Beal.ElevenSignedTail
public import Proofs.Beal.ElevenRootCount
import Mathlib.Tactic.NormNum.Prime

/-! # Split tags: fibers of five over one real-field prime (B83 split)

Fix a rational prime p not dividing 14080. B85 (`ElevenResidueTags`) shows every prime of norm p
in the degree-25 field L is a tag prime 𝔭_{p,r}, the kernel of b ↦ r for a root r of
F = G(x⁵) modulo p. This module works per prime p, with no certificate.

1. **Common base prime** (`comap_tagIdeal_eq`). If r₁⁵ = r₂⁵, the tag primes contract to the same
   prime of the real quintic integer ring 𝓞K. The proof clears denominators through b⁵: with D the
   discriminant of the absolute power basis, D·x lies in ℤ[b⁵] for every x ∈ 𝓞K
   (`exists_fifth_clear`), using B85's clearing in ℤ[b] and the K-linear independence of
   1, b, …, b⁴. The converse holds as well (`fifth_eq_of_comap_eq`).
2. **Fibers of five.** For p ≡ 1 mod 5, the primes of norm p split by the value r⁵ of their tag.
   Each nonempty group is the five tag primes at r·ζᵏ, all over one 𝓞K-prime, so B89/B91 give a
   block lower bound of −3·w(p, 1).
   *Statement shape.* The groups are exposed as blocks `fifthBlock X p n`, labelled by pairs
   (p, n) of natural numbers, where n is the tag value r⁵ as a natural number below p
   (`tagFifth`). The labels carry no proofs, so one index type ℕ × ℕ serves all p at once, and
   the blocks are pairwise disjoint for every family of labels (`fifthBlock_pairwiseDisjoint`).
   They lie in the tail above the head cutoff (`fifthBlock_subset_tail`), satisfy B91's per-block
   hypothesis of `signedLoss_le_of_blocks` with cost 3·w(p, 1) (`fifthBlock_lower_bound`), equal
   `firstPowers` of an actual quintuple (`fifthBlock_eq_firstPowers`), and have exactly five terms
   at (p, 1) when nonempty (`fifthBlock_count`, `vieta_block_count`). That count is the credit
   B103's `rest_le_of_counts` takes at (p, 1). The summed form over all primes of norm p is
   `sum_norm_lower_bound` (−3g·w), `sum_norm_lower_bound_fifteen` (−15·w) and
   `sum_norm_lower_bound_vieta` (g bounded by the Vieta roots passing the fifth-power test).
3. **Uncertified counts.** `atMostPrimes_five` (p ≢ 1 mod 5) and `atMostPrimes_twentyFive`.
-/

@[expose] public section

namespace Proofs.Beal.ElevenSplitTags

open Polynomial NumberField IsDedekindDomain ElevenResidueTags ElevenWeilInterface
  ElevenClassCharacterTest ElevenSignedTail
open scoped NumberField Classical

local notation "K" => ElevenRealField
local notation "L" => ElevenSelmerField
local notation "OK" => 𝓞 ElevenRealField
local notation "OL" => 𝓞 ElevenSelmerField
/-- The radicand d = b⁵ in the real integer ring. -/
local notation "dK" => (elevenRadicand elevenRealTrace : 𝓞 ElevenRealField)

/-! ## Clearing in the real subfield through b⁵ -/

/-- Every integer polynomial splits into five residue classes of exponents modulo 5. -/
theorem exists_fifth_decomp (q : ℤ[X]) :
    ∃ g : ℕ → ℤ[X], q = ∑ j ∈ Finset.range 5, X ^ j * expand ℤ 5 (g j) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨g', hg'⟩ := hq
    refine ⟨fun j => g j + g' j, ?_⟩
    rw [hg, hg', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, mul_add]
  | monomial n a =>
    refine ⟨fun j => if j = n % 5 then monomial (n / 5) a else 0, ?_⟩
    rw [Finset.sum_eq_single (n % 5)]
    · dsimp only
      rw [ite_eq_left rfl, expand_monomial, X_pow_mul_monomial]
      rw [Nat.div_add_mod']
    · intro j _ hj
      dsimp only
      rw [ite_eq_right hj, map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt n (by norm_num))) h

/-- The powers 1, b, …, b⁴ are linearly independent over the real field: the constant
coordinate of a K-combination equal to an element of K is that element. -/
theorem coeff_zero_of_sum (k : ℕ → K) (c : K)
    (h : ∑ j ∈ Finset.range 5, elevenSelmerGenerator ^ j * algebraMap K L (k j) =
      algebraMap K L c) : k 0 = c := by
  let P : K[X] := ∑ j ∈ Finset.range 5, C (k j) * X ^ j - C c
  rw [AdjoinRoot.algebraMap_eq] at h
  have hP : AdjoinRoot.mk elevenSelmerPolynomial P = 0 := by
    simp only [P, map_sub, map_sum, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    rw [sub_eq_zero, ← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdvd := AdjoinRoot.mk_eq_zero.mp hP
  have hdeg : P.natDegree < elevenSelmerPolynomial.natDegree := by
    rw [natDegree_X_pow_sub_C]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_C, Nat.max_def]
    have : (∑ j ∈ Finset.range 5, C (k j) * X ^ j).natDegree ≤ 4 :=
      natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
    split_ifs <;> omega
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  have hc := congrArg (fun f : K[X] => f.coeff 0) h0
  simpa [P, Finset.sum_range_succ, coeff_C_mul_X_pow, sub_eq_zero] using hc

theorem coe_radicandK : ((dK : OK) : K) = elevenRadicand realTraceElement := by
  change (algebraMap OK K) (elevenRadicand elevenRealTrace) = _
  simp only [elevenRadicand, map_add, map_sub, map_pow, map_neg, map_mul, map_ofNat]
  rfl

theorem aeval_coe_K (q : ℤ[X]) (x : OK) : ((aeval x q : OK) : K) = aeval (x : K) q := by
  have h := Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := algebraMap OK K)
    (Subsingleton.elim _ _) q x
  rw [Polynomial.map_id] at h
  exact h

/-- **Clearing through b⁵.** With D the discriminant of the absolute power basis, D·x lies in
ℤ[d] ⊆ 𝓞K, d = b⁵, for every x in the real integer ring. -/
theorem exists_fifth_clear (D : ℤ) (hD : (D : ℚ) = Algebra.discr ℚ elevenAbsolutePowerBasis.basis)
    (x : OK) : ∃ q : ℤ[X], (D : OK) * x = aeval dK q := by
  obtain ⟨q, hq⟩ := eleven_clear D hD (algebraMap OK OL x)
  obtain ⟨g, hg⟩ := exists_fifth_decomp q
  refine ⟨g 0, ?_⟩
  have hL : aeval elevenSelmerGenerator q = algebraMap K L ((D : K) * (x : K)) := by
    rw [← aeval_integral_coe, hq, map_mul (algebraMap K L), map_intCast]
    change algebraMap OL L ((D : OL) * algebraMap OK OL x) = _
    rw [map_mul, map_intCast]
    rfl
  have hsplit : aeval elevenSelmerGenerator q = ∑ j ∈ Finset.range 5,
      elevenSelmerGenerator ^ j * algebraMap K L (aeval ((dK : OK) : K) (g j)) := by
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, aeval_X, expand_aeval, elevenSelmerGenerator_pow, ← coe_radicandK,
      Polynomial.aeval_algebraMap_apply]
  have h0 := coeff_zero_of_sum _ _ (hsplit.symm.trans hL)
  apply Subtype.ext
  change algebraMap OK K ((D : OK) * x) = ((aeval dK (g 0) : OK) : K)
  rw [aeval_coe_K, h0, map_mul, map_intCast]

/-! ## Step 1: a common base prime -/

variable {p : ℕ} [Fact p.Prime]

/-- Times D, the residue at r of an element of the real integer ring depends only on r⁵. -/
theorem tagHom_base_mul (hp : (14080 : ZMod p) ≠ 0) {D : ℤ}
    (hD : (D : ℚ) = Algebra.discr ℚ elevenAbsolutePowerBasis.basis) (x : OK) :
    ∃ q : ℤ[X], ∀ (r : ZMod p) (hr : aeval r elevenIntegralPolynomial = 0),
      (D : ZMod p) * tagHom hp r hr (algebraMap OK OL x) = aeval (r ^ 5) q := by
  obtain ⟨q, hq⟩ := exists_fifth_clear D hD x
  refine ⟨q, fun r hr => ?_⟩
  have e1 : (D : OL) * algebraMap OK OL x = aeval (elevenSelmerIntegral ^ 5) q := by
    rw [elevenSelmerIntegral_pow, Polynomial.aeval_algebraMap_apply, ← hq, map_mul, map_intCast]
  have e2 := congrArg (tagHom hp r hr) e1
  rw [map_mul, map_intCast] at e2
  have h3 := Polynomial.aeval_algHom_apply (tagHom hp r hr).toIntAlgHom (elevenSelmerIntegral ^ 5) q
  change aeval (tagHom hp r hr (elevenSelmerIntegral ^ 5)) q =
    tagHom hp r hr (aeval (elevenSelmerIntegral ^ 5) q) at h3
  rw [e2, ← h3, map_pow, tagHom_gen]

/-- Two roots with the same fifth power give the same residue on the real integer ring. -/
theorem tagHom_base_eq (hp : (14080 : ZMod p) ≠ 0) {r₁ r₂ : ZMod p}
    (h₁ : aeval r₁ elevenIntegralPolynomial = 0) (h₂ : aeval r₂ elevenIntegralPolynomial = 0)
    (h : r₁ ^ 5 = r₂ ^ 5) (x : OK) :
    tagHom hp r₁ h₁ (algebraMap OK OL x) = tagHom hp r₂ h₂ (algebraMap OK OL x) := by
  obtain ⟨D, hD, hDp⟩ := eleven_power_basis_good_prime hp
  obtain ⟨q, hq⟩ := tagHom_base_mul hp hD x
  exact mul_left_cancel₀ hDp ((hq r₁ h₁).trans (h ▸ (hq r₂ h₂).symm))

/-- **Common base prime.** Tag primes at roots with equal fifth powers contract to the same
prime of the real integer ring. -/
theorem comap_tagIdeal_eq (hp : (14080 : ZMod p) ≠ 0) {r₁ r₂ : ZMod p}
    (h₁ : aeval r₁ elevenIntegralPolynomial = 0) (h₂ : aeval r₂ elevenIntegralPolynomial = 0)
    (h : r₁ ^ 5 = r₂ ^ 5) :
    (tagIdeal hp r₁).comap (algebraMap OK OL) = (tagIdeal hp r₂).comap (algebraMap OK OL) := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, tagIdeal_eq hp h₁, tagIdeal_eq hp h₂, RingHom.mem_ker,
    RingHom.mem_ker, tagHom_base_eq hp h₁ h₂ h x]

/-- The converse: equal contractions force equal fifth powers, since b⁵ lies in the real ring. -/
theorem fifth_eq_of_comap_eq (hp : (14080 : ZMod p) ≠ 0) {r₁ r₂ : ZMod p}
    (h₁ : aeval r₁ elevenIntegralPolynomial = 0) (h₂ : aeval r₂ elevenIntegralPolynomial = 0)
    (h : (tagIdeal hp r₁).comap (algebraMap OK OL) = (tagIdeal hp r₂).comap (algebraMap OK OL)) :
    r₁ ^ 5 = r₂ ^ 5 := by
  let y : OK := dK - ((r₁ ^ 5).val : OK)
  have hy : ∀ (r : ZMod p) (hr : aeval r elevenIntegralPolynomial = 0),
      tagHom hp r hr (algebraMap OK OL y) = r ^ 5 - r₁ ^ 5 := by
    intro r hr
    rw [map_sub, map_natCast, ← elevenSelmerIntegral_pow, map_sub, map_natCast, map_pow,
      tagHom_gen, ZMod.natCast_zmod_val]
  have hmem : y ∈ (tagIdeal hp r₁).comap (algebraMap OK OL) := by
    rw [Ideal.mem_comap, tagIdeal_eq hp h₁, RingHom.mem_ker, hy r₁ h₁, sub_self]
  rw [h, Ideal.mem_comap, tagIdeal_eq hp h₂, RingHom.mem_ker, hy r₂ h₂, sub_eq_zero] at hmem
  exact hmem.symm

/-- The prime of the real integer ring below the tag prime at r. -/
noncomputable def basePrime (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) : HeightOneSpectrum OK where
  asIdeal := (tagIdeal hp r).comap (algebraMap OK OL)
  isPrime := by
    have := (tagIdeal_isMaximal hp hr).isPrime
    exact Ideal.comap_isPrime _ _
  ne_bot := by
    intro hb
    have hmem : ((p : ℕ) : OK) ∈ (tagIdeal hp r).comap (algebraMap OK OL) := by
      rw [Ideal.mem_comap, map_natCast, tagIdeal_eq hp hr, RingHom.mem_ker, map_natCast,
        ZMod.natCast_self]
    rw [hb, Ideal.mem_bot] at hmem
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hmem)

theorem liesOver_basePrime (hp : (14080 : ZMod p) ≠ 0) {r s : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hs : aeval s elevenIntegralPolynomial = 0)
    (h : s ^ 5 = r ^ 5) : (tagIdeal hp s).LiesOver (basePrime hp hr).asIdeal :=
  ⟨comap_tagIdeal_eq hp hr hs h.symm⟩
/-! ## Step 2: fibers of five -/

/-- If 5 divides p − 1, ZMod p has a primitive fifth root of unity. -/
theorem exists_zeta (h5 : p % 5 = 1) : ∃ ζ : ZMod p, IsPrimitiveRoot ζ 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hcard : 5 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 5 hcard
  refine ⟨(g : ZMod p), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, ← hg]
  exact IsPrimitiveRoot.orderOf g

theorem fifth_mul_zeta {r ζ : ZMod p} (hζ : ζ ^ 5 = 1) (k : ℕ) : (r * ζ ^ k) ^ 5 = r ^ 5 := by
  rw [mul_pow, ← pow_mul, mul_comm k 5, pow_mul, hζ, one_pow, mul_one]

theorem root_mul_zeta {r ζ : ZMod p} (hr : aeval r elevenIntegralPolynomial = 0)
    (hζ : ζ ^ 5 = 1) (k : ℕ) : aeval (r * ζ ^ k) elevenIntegralPolynomial = 0 := by
  rw [ElevenRootCount.aeval_F, fifth_mul_zeta hζ, ← ElevenRootCount.aeval_F]
  exact hr

/-- The five tag primes at r·ζᵏ, k < 5. -/
noncomputable def quint (hp : (14080 : ZMod p) ≠ 0) {r ζ : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hζ : IsPrimitiveRoot ζ 5) :
    Fin 5 → HeightOneSpectrum OL :=
  fun k => tagPrime hp (root_mul_zeta hr hζ.pow_eq_one k)

theorem quint_asIdeal (hp : (14080 : ZMod p) ≠ 0) {r ζ : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hζ : IsPrimitiveRoot ζ 5) (k : Fin 5) :
    (quint hp hr hζ k).asIdeal = tagIdeal hp (r * ζ ^ (k : ℕ)) := rfl

theorem quint_injective (hp : (14080 : ZMod p) ≠ 0) {r ζ : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hζ : IsPrimitiveRoot ζ 5) :
    Function.Injective (quint hp hr hζ) := by
  intro k₁ k₂ hk
  have hr0 : r ≠ 0 := ElevenRootCount.ne_zero_of_mem_rootSet hp (ElevenRootCount.mem_rootSet.mpr hr)
  have h := tagIdeal_injective hp (root_mul_zeta hr hζ.pow_eq_one k₁)
    (root_mul_zeta hr hζ.pow_eq_one k₂) (by
      rw [← quint_asIdeal hp hr hζ, ← quint_asIdeal hp hr hζ, hk])
  exact Fin.ext (hζ.pow_inj k₁.isLt k₂.isLt (mul_left_cancel₀ hr0 h))

theorem quint_norm (hp : (14080 : ZMod p) ≠ 0) {r ζ : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hζ : IsPrimitiveRoot ζ 5) (k : Fin 5) :
    primeNorm (quint hp hr hζ k) = p :=
  absNorm_tagIdeal hp (root_mul_zeta hr hζ.pow_eq_one k)

theorem quint_liesOver (hp : (14080 : ZMod p) ≠ 0) {r ζ : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hζ : IsPrimitiveRoot ζ 5) (k : Fin 5) :
    (quint hp hr hζ k).asIdeal.LiesOver (basePrime hp hr).asIdeal :=
  liesOver_basePrime hp hr (root_mul_zeta hr hζ.pow_eq_one k) (fifth_mul_zeta hζ.pow_eq_one k)

/-- Every root with the same fifth power is one of the r·ζᵏ. -/
theorem exists_zeta_pow_of_fifth_eq (hp : (14080 : ZMod p) ≠ 0) {r s ζ : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hζ : IsPrimitiveRoot ζ 5) (h : s ^ 5 = r ^ 5) :
    ∃ k : Fin 5, s = r * ζ ^ (k : ℕ) := by
  have hr0 : r ≠ 0 := ElevenRootCount.ne_zero_of_mem_rootSet hp (ElevenRootCount.mem_rootSet.mpr hr)
  have h1 : (s / r) ^ 5 = 1 := by rw [div_pow, h, div_self (pow_ne_zero 5 hr0)]
  obtain ⟨i, hi, hz⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨⟨i, hi⟩, ?_⟩
  change s = r * ζ ^ i
  rw [hz, mul_div_cancel₀ _ hr0]

/-! ### The tag value and the blocks -/

/-- The fifth power of the tag of a prime of norm p, as a natural number below p. It is 0 when p
is not a good prime or the norm is not p. The value is canonical: it does not depend on the
choice of tag, because distinct roots give distinct tag primes. -/
noncomputable def tagFifth (p : ℕ) (v : HeightOneSpectrum OL) : ℕ := by
  classical
  exact if h : p.Prime ∧ (14080 : ZMod p) ≠ 0 ∧ primeNorm v = p then
    haveI : Fact p.Prime := ⟨h.1⟩
    ((exists_tag_of_absNorm h.2.1 v.asIdeal h.2.2).choose ^ 5).val
  else 0

theorem tagFifth_eq (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) {v : HeightOneSpectrum OL}
    (hv : v.asIdeal = tagIdeal hp r) : tagFifth p v = (r ^ 5).val := by
  have hn : primeNorm v = p := by
    rw [primeNorm, hv, absNorm_tagIdeal hp hr]
  have hc : p.Prime ∧ (14080 : ZMod p) ≠ 0 ∧ primeNorm v = p := ⟨Fact.out, hp, hn⟩
  unfold tagFifth
  rw [dite_eq_left hc]
  have hs := (exists_tag_of_absNorm hc.2.1 v.asIdeal hc.2.2).choose_spec
  rw [tagIdeal_injective hp hs.1 hr (hs.2.symm.trans hv)]

/-- The first-power block of the primes of norm p ≤ X whose tag has fifth power n. -/
noncomputable def fifthBlock (X p n : ℕ) : Finset (PrimePower L) :=
  ((primesUpTo L X).filter fun v => primeNorm v = p ∧ tagFifth p v = n).image fun v => ⟨v, 1⟩

theorem mem_fifthBlock {X p n : ℕ} {a : PrimePower L} :
    a ∈ fifthBlock X p n ↔
      primeNorm a.1 ≤ X ∧ primeNorm a.1 = p ∧ tagFifth p a.1 = n ∧ a.2 = 1 := by
  constructor
  · intro ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_filter, mem_primesUpTo] at hv
    exact ⟨hv.1, hv.2.1, hv.2.2, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨v, j⟩ := a
    change j = 1 at h4
    subst h4
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr h1, h2, h3⟩, rfl⟩

/-- Blocks with different labels (p, n) are disjoint, for any family of labels. -/
theorem fifthBlock_pairwiseDisjoint (X : ℕ) (s : Set (ℕ × ℕ)) :
    s.PairwiseDisjoint fun i => fifthBlock X i.1 i.2 := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun a hi hj => hij ?_
  obtain ⟨-, hi1, hi2, -⟩ := mem_fifthBlock.mp hi
  obtain ⟨-, hj1, hj2, -⟩ := mem_fifthBlock.mp hj
  have h1 : i.1 = j.1 := hi1.symm.trans hj1
  refine Prod.ext h1 ?_
  rw [← hi2, ← hj2, h1]

/-- A block at a norm above the head cutoff lies in the tail. -/
theorem fifthBlock_subset_tail {X Y p : ℕ} (hY : Y < p) (n : ℕ) :
    fifthBlock X p n ⊆ tailPowers L X Y := by
  intro a ha
  obtain ⟨h1, h2, -, h4⟩ := mem_fifthBlock.mp ha
  apply mem_tailPowers.mpr
  refine ⟨h1, h2 ▸ hY, ?_⟩
  rw [h4]
  exact (mem_exponents_of_two_le (two_le_primeNorm _)).mpr ⟨le_rfl, by simpa using h1⟩

/-- Each prime of norm p ≤ X lies in the block labelled by its own tag value. -/
theorem mem_fifthBlock_self {X p : ℕ} {v : HeightOneSpectrum OL} (hX : primeNorm v ≤ X)
    (hv : primeNorm v = p) : (⟨v, 1⟩ : PrimePower L) ∈ fifthBlock X p (tagFifth p v) :=
  mem_fifthBlock.mpr ⟨hX, hv, rfl, rfl⟩

/-- **The block is a quintuple.** At a good p ≡ 1 mod 5 with p ≤ X, the block at r⁵ is the set of
first powers of the five tag primes at r·ζᵏ. -/
theorem fifthBlock_eq_firstPowers (hp : (14080 : ZMod p) ≠ 0) {r ζ : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hζ : IsPrimitiveRoot ζ 5) {X : ℕ} (hX : p ≤ X) :
    fifthBlock X p (r ^ 5).val = firstPowers (quint hp hr hζ) := by
  ext a
  rw [mem_fifthBlock, firstPowers, Finset.mem_image]
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    obtain ⟨s, hs, hv⟩ := exists_tag_of_absNorm hp a.1.asIdeal h2
    rw [tagFifth_eq hp hs hv] at h3
    obtain ⟨k, rfl⟩ := exists_zeta_pow_of_fifth_eq hp hr hζ (ZMod.val_injective p h3)
    refine ⟨k, Finset.mem_univ _, ?_⟩
    obtain ⟨v, j⟩ := a
    change j = 1 at h4
    subst h4
    exact Sigma.ext (HeightOneSpectrum.ext hv.symm) HEq.rfl
  · rintro ⟨k, -, rfl⟩
    refine ⟨(quint_norm hp hr hζ k).trans_le hX, quint_norm hp hr hζ k, ?_, rfl⟩
    rw [tagFifth_eq hp (root_mul_zeta hr hζ.pow_eq_one k) (quint_asIdeal hp hr hζ k),
      fifth_mul_zeta hζ.pow_eq_one]

/-- **Block lower bound.** At a good p ≡ 1 mod 5, every block costs at most three weights. An
empty block costs nothing. -/
theorem fifthBlock_lower_bound (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1)
    (χ : ClassGroup OL →* ℤˣ) (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w p 1) (X n : ℕ) :
    -(3 * w p 1) ≤ ∑ a ∈ fifthBlock X p n, contribution w χ a := by
  rcases (fifthBlock X p n).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he, Finset.sum_empty]
    linarith
  obtain ⟨h1, h2, h3, -⟩ := mem_fifthBlock.mp ha
  obtain ⟨r, hr, hv⟩ := exists_tag_of_absNorm hp a.1.asIdeal h2
  rw [tagFifth_eq hp hr hv] at h3
  subst h3
  obtain ⟨ζ, hζ⟩ := exists_zeta h5
  rw [fifthBlock_eq_firstPowers hp hr hζ (h2 ▸ h1)]
  have hQ : (basePrime hp hr).asIdeal.absNorm = p := by
    rw [← (ElevenSplitPrimeProduct.five_prime_product (basePrime hp hr) (quint hp hr hζ)
      (quint_injective hp hr hζ) (quint_liesOver hp hr hζ)).2 0]
    exact quint_norm hp hr hζ 0
  have h := firstPowers_lower_bound χ (basePrime hp hr) (quint hp hr hζ)
    (quint_injective hp hr hζ) (quint_liesOver hp hr hζ) w (by rw [hQ]; exact hw)
  rwa [hQ] at h

/-- **Removed-term count.** A nonempty block at a good p ≡ 1 mod 5 has exactly five terms, all
with base norm p and exponent 1. The filter is B103's `fiber (fifthBlock X p n) (p, 1)` unfolded. -/
theorem fifthBlock_count (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) {X : ℕ} (hX : p ≤ X) :
    ((fifthBlock X p (r ^ 5).val).filter fun a => (primeNorm a.1, a.2) = (p, 1)).card = 5 := by
  obtain ⟨ζ, hζ⟩ := exists_zeta h5
  rw [Finset.filter_true_of_mem fun a ha => by
    obtain ⟨-, h2, -, h4⟩ := mem_fifthBlock.mp ha
    rw [h2, h4]]
  rw [fifthBlock_eq_firstPowers hp hr hζ hX, firstPowers,
    Finset.card_image_of_injective _ fun i j h => quint_injective hp hr hζ (congrArg Sigma.fst h),
    Finset.card_univ, Fintype.card_fin]

/-! ### The fifth-power classes -/

/-- The values r⁵ over the roots r of F modulo p: one class per nonempty group. -/
noncomputable def fifthClasses (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact (ElevenRootCount.rootSet p).image (· ^ 5)

theorem mem_fifthClasses {c : ZMod p} :
    c ∈ fifthClasses p ↔ ∃ r, aeval r elevenIntegralPolynomial = 0 ∧ r ^ 5 = c := by
  classical
  simp [fifthClasses, ElevenRootCount.mem_rootSet]

/-- The quintic G over ZMod p. -/
noncomputable def quinticG (p : ℕ) : (ZMod p)[X] :=
  X ^ 5 + C 6 * X ^ 4 - C 12 * X ^ 3 - C 32 * X ^ 2 + C 16 * X + C 32

/-- At most five classes, since every class is a root of G. -/
theorem card_fifthClasses_le : (fifthClasses p).card ≤ 5 := by
  classical
  have hmonic : (quinticG p).Monic := by
    unfold quinticG
    monicity!
  have hdeg : (quinticG p).natDegree ≤ 5 := by
    unfold quinticG
    compute_degree
  have hsub : fifthClasses p ⊆ (quinticG p).roots.toFinset := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := mem_fifthClasses.mp hc
    rw [Multiset.mem_toFinset, mem_roots hmonic.ne_zero, IsRoot, ← hr, ElevenRootCount.aeval_F]
    simp only [quinticG, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  calc (fifthClasses p).card ≤ (quinticG p).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (quinticG p).roots := Multiset.toFinset_card_le _
    _ ≤ (quinticG p).natDegree := card_roots' _
    _ ≤ 5 := hdeg

/-- The number of Vieta roots cᵢ of G passing the fifth-power test cᵢ^((p−1)/5) ≡ 1. -/
def fifthCount (p c₀ c₁ c₂ c₃ c₄ : ℕ) : ℕ :=
  (if ElevenRootCount.powMod p c₀ ((p - 1) / 5) = 1 then 1 else 0) +
  (if ElevenRootCount.powMod p c₁ ((p - 1) / 5) = 1 then 1 else 0) +
  (if ElevenRootCount.powMod p c₂ ((p - 1) / 5) = 1 then 1 else 0) +
  (if ElevenRootCount.powMod p c₃ ((p - 1) / 5) = 1 then 1 else 0) +
  (if ElevenRootCount.powMod p c₄ ((p - 1) / 5) = 1 then 1 else 0)

omit [Fact p.Prime] in
/-- When p ≡ 1 mod 5, B83's fibre bound is five times the class count. -/
theorem five_mul_fifthCount (h5 : p % 5 = 1) (c₀ c₁ c₂ c₃ c₄ : ℕ) :
    5 * fifthCount p c₀ c₁ c₂ c₃ c₄ =
      ElevenRootCount.fifthBound p c₀ + ElevenRootCount.fifthBound p c₁ +
        ElevenRootCount.fifthBound p c₂ + ElevenRootCount.fifthBound p c₃ +
        ElevenRootCount.fifthBound p c₄ := by
  unfold fifthCount ElevenRootCount.fifthBound
  simp only [ite_eq_left h5]
  split_ifs <;> omega

/-- A class passes the fifth-power test. -/
theorem powMod_of_mem_fifthClasses (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1) {c : ℕ}
    (hc : (c : ZMod p) ∈ fifthClasses p) : ElevenRootCount.powMod p c ((p - 1) / 5) = 1 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨r, hr, hrc⟩ := mem_fifthClasses.mp hc
  have hr0 : r ≠ 0 := ElevenRootCount.ne_zero_of_mem_rootSet hp (ElevenRootCount.mem_rootSet.mpr hr)
  have hk : 5 * ((p - 1) / 5) = p - 1 := by omega
  have h1 : ((ElevenRootCount.powMod p c ((p - 1) / 5) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [ElevenRootCount.powMod_spec, ← hrc, ← pow_mul, hk, Nat.cast_one]
    exact ZMod.pow_card_sub_one_eq_one hr0
  have hlt : ElevenRootCount.powMod p c ((p - 1) / 5) < p := Nat.mod_lt _ hpp.pos
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hpp.one_lt] at h1

/-- The test set of Vieta roots: cᵢ is listed when it passes the fifth-power test. -/
noncomputable def testSet (p c : ℕ) : Finset (ZMod p) := by
  classical
  exact if ElevenRootCount.powMod p c ((p - 1) / 5) = 1 then {(c : ZMod p)} else ∅

/-- **Refined class count.** If G ≡ ∏ (Y − cᵢ) modulo a good p ≡ 1 mod 5, the classes are among
the cᵢ that pass the fifth-power test. -/
theorem card_fifthClasses_le_fifthCount (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1)
    {c₀ c₁ c₂ c₃ c₄ : ℕ} (h : ElevenRootCount.vietaChecked p c₀ c₁ c₂ c₃ c₄ = true) :
    (fifthClasses p).card ≤ fifthCount p c₀ c₁ c₂ c₃ c₄ := by
  classical
  have hsub : fifthClasses p ⊆
      testSet p c₀ ∪ testSet p c₁ ∪ testSet p c₂ ∪ testSet p c₃ ∪ testSet p c₄ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_fifthClasses.mp hx
    have h0 := hr
    rw [ElevenRootCount.aeval_F, ElevenRootCount.vietaChecked_sound h] at h0
    simp only [mul_eq_zero, sub_eq_zero] at h0
    have hin : ∀ c : ℕ, r ^ 5 = (c : ZMod p) → r ^ 5 ∈ testSet p c := by
      intro c hc
      have hm : (c : ZMod p) ∈ fifthClasses p := hc ▸ hx
      simp only [testSet, ite_eq_left (powMod_of_mem_fifthClasses hp h5 hm), hc,
        Finset.mem_singleton]
    simp only [Finset.mem_union]
    rcases h0 with (((h0 | h0) | h0) | h0) | h0
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hin _ h0))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hin _ h0))))
    · exact Or.inl (Or.inl (Or.inr (hin _ h0)))
    · exact Or.inl (Or.inr (hin _ h0))
    · exact Or.inr (hin _ h0)
  have hcard : ∀ c, (testSet p c).card ≤
      if ElevenRootCount.powMod p c ((p - 1) / 5) = 1 then 1 else 0 := by
    intro c
    unfold testSet
    split_ifs <;> simp
  have := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (testSet p c₀ ∪ testSet p c₁ ∪ testSet p c₂ ∪ testSet p c₃)
    (testSet p c₄)
  have u2 := Finset.card_union_le (testSet p c₀ ∪ testSet p c₁ ∪ testSet p c₂) (testSet p c₃)
  have u3 := Finset.card_union_le (testSet p c₀ ∪ testSet p c₁) (testSet p c₂)
  have u4 := Finset.card_union_le (testSet p c₀) (testSet p c₁)
  have b0 := hcard c₀
  have b1 := hcard c₁
  have b2 := hcard c₂
  have b3 := hcard c₃
  have b4 := hcard c₄
  unfold fifthCount
  omega

/-! ### The summed bound over all primes of norm p -/

/-- Each prime of norm p ≤ X has its tag value among the classes. -/
theorem tagFifth_mem (hp : (14080 : ZMod p) ≠ 0) {v : HeightOneSpectrum OL} (hv : primeNorm v = p) :
    tagFifth p v ∈ (fifthClasses p).image ZMod.val := by
  obtain ⟨r, hr, hvr⟩ := exists_tag_of_absNorm hp v.asIdeal hv
  rw [tagFifth_eq hp hr hvr]
  exact Finset.mem_image_of_mem _ (mem_fifthClasses.mpr ⟨r, hr, rfl⟩)

/-- The primes of norm p are the disjoint union of the blocks at the classes. -/
theorem sum_norm_eq_sum_blocks (hp : (14080 : ZMod p) ≠ 0) (χ : ClassGroup OL →* ℤˣ)
    (w : ℕ → ℕ → ℝ) (X : ℕ) :
    ∑ v ∈ (primesUpTo L X).filter (fun v => primeNorm v = p),
        w (primeNorm v) 1 * signVal (χ (primeClass v)) =
      ∑ n ∈ (fifthClasses p).image ZMod.val, ∑ a ∈ fifthBlock X p n, contribution w χ a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := tagFifth p)
    (fun v hv => tagFifth_mem hp (Finset.mem_filter.mp hv).2)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fifthBlock, Finset.sum_image (fun v _ u _ h => congrArg Sigma.fst h), Finset.filter_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [contribution, pow_one]

/-- **Summed bound.** At a good p ≡ 1 mod 5, the primes of norm p contribute at least
−3g·w(p, 1), where g is the number of fifth-power classes. -/
theorem sum_norm_lower_bound (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1)
    (χ : ClassGroup OL →* ℤˣ) (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w p 1) (X : ℕ) :
    -(3 * (fifthClasses p).card * w p 1) ≤
      ∑ v ∈ (primesUpTo L X).filter (fun v => primeNorm v = p),
        w (primeNorm v) 1 * signVal (χ (primeClass v)) := by
  rw [sum_norm_eq_sum_blocks hp χ w X]
  have h := Finset.sum_le_sum fun n (_ : n ∈ (fifthClasses p).image ZMod.val) =>
    fifthBlock_lower_bound hp h5 χ w hw X n
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have hc : (((fifthClasses p).image ZMod.val).card : ℝ) ≤ (fifthClasses p).card :=
    Nat.cast_le.mpr Finset.card_image_le
  nlinarith

/-- **Clean corollary.** At most five classes, so at least −15·w(p, 1). -/
theorem sum_norm_lower_bound_fifteen (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1)
    (χ : ClassGroup OL →* ℤˣ) (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w p 1) (X : ℕ) :
    -(15 * w p 1) ≤
      ∑ v ∈ (primesUpTo L X).filter (fun v => primeNorm v = p),
        w (primeNorm v) 1 * signVal (χ (primeClass v)) := by
  have h := sum_norm_lower_bound hp h5 χ w hw X
  have hc : ((fifthClasses p).card : ℝ) ≤ 5 := by exact_mod_cast card_fifthClasses_le
  nlinarith

/-- **Refined corollary.** With a Vieta factorization of G, g is at most the number of cᵢ
passing the fifth-power test. -/
theorem sum_norm_lower_bound_vieta (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1)
    {c₀ c₁ c₂ c₃ c₄ : ℕ} (hv : ElevenRootCount.vietaChecked p c₀ c₁ c₂ c₃ c₄ = true)
    (χ : ClassGroup OL →* ℤˣ) (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w p 1) (X : ℕ) :
    -(3 * fifthCount p c₀ c₁ c₂ c₃ c₄ * w p 1) ≤
      ∑ v ∈ (primesUpTo L X).filter (fun v => primeNorm v = p),
        w (primeNorm v) 1 * signVal (χ (primeClass v)) := by
  have h := sum_norm_lower_bound hp h5 χ w hw X
  have hc : ((fifthClasses p).card : ℝ) ≤ fifthCount p c₀ c₁ c₂ c₃ c₄ := by
    exact_mod_cast card_fifthClasses_le_fifthCount hp h5 hv
  nlinarith

/-- Block form of the Vieta data: every prime of norm p ≤ X lies in a block labelled
(p, cᵢ mod p) with cᵢ passing the test, and each such block has five terms. -/
theorem mem_vieta_block (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1)
    {c₀ c₁ c₂ c₃ c₄ : ℕ} (hv : ElevenRootCount.vietaChecked p c₀ c₁ c₂ c₃ c₄ = true)
    {X : ℕ} {v : HeightOneSpectrum OL} (hX : primeNorm v ≤ X) (hn : primeNorm v = p) :
    ∃ c ∈ [c₀, c₁, c₂, c₃, c₄], ElevenRootCount.powMod p c ((p - 1) / 5) = 1 ∧
      (⟨v, 1⟩ : PrimePower L) ∈ fifthBlock X p (c % p) := by
  obtain ⟨r, hr, hvr⟩ := exists_tag_of_absNorm hp v.asIdeal hn
  have h0 := hr
  rw [ElevenRootCount.aeval_F, ElevenRootCount.vietaChecked_sound hv] at h0
  simp only [mul_eq_zero, sub_eq_zero] at h0
  have key : ∀ c : ℕ, r ^ 5 = (c : ZMod p) → ElevenRootCount.powMod p c ((p - 1) / 5) = 1 ∧
      (⟨v, 1⟩ : PrimePower L) ∈ fifthBlock X p (c % p) := by
    intro c hc
    refine ⟨powMod_of_mem_fifthClasses hp h5 (hc ▸ mem_fifthClasses.mpr ⟨r, hr, rfl⟩), ?_⟩
    have ht := tagFifth_eq hp hr hvr
    rw [hc, ZMod.val_natCast] at ht
    exact ht ▸ mem_fifthBlock_self hX hn
  rcases h0 with (((h0 | h0) | h0) | h0) | h0
  · exact ⟨c₀, by simp, key _ h0⟩
  · exact ⟨c₁, by simp, key _ h0⟩
  · exact ⟨c₂, by simp, key _ h0⟩
  · exact ⟨c₃, by simp, key _ h0⟩
  · exact ⟨c₄, by simp, key _ h0⟩

/-- The fifth-power criterion: if c^((p−1)/5) = 1 then c is a fifth power. The fifth powers
of the p − 1 units fill the at most (p − 1)/5 roots of Y^((p−1)/5) = 1. -/
theorem exists_fifth_root (h5 : p % 5 = 1) {c : ZMod p} (hc : c ^ ((p - 1) / 5) = 1) :
    ∃ x : ZMod p, x ^ 5 = c := by
  have hpp : p.Prime := Fact.out
  have h2 := hpp.two_le
  have hm : 5 * ((p - 1) / 5) = p - 1 := by omega
  have hm0 : 0 < (p - 1) / 5 := by omega
  let N : Finset (ZMod p) := Finset.univ.filter fun x => x ≠ 0
  let A : Finset (ZMod p) := (nthRoots ((p - 1) / 5) (1 : ZMod p)).toFinset
  have hN : N.card = p - 1 := by
    simp only [N, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have hsub : N.image (fun x => x ^ 5) ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_nthRoots hm0, ← pow_mul, hm]
    exact ZMod.pow_card_sub_one_eq_one (Finset.mem_filter.mp hx).2
  have hA : A.card ≤ (p - 1) / 5 := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hfib := Finset.card_le_mul_card_image (f := fun x : ZMod p => x ^ 5) N 5 fun y _ => by
    calc (N.filter fun x => x ^ 5 = y).card ≤ (nthRoots 5 y).toFinset.card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Multiset.mem_toFinset, mem_nthRoots (by norm_num)]
          exact (Finset.mem_filter.mp hx).2
      _ ≤ Multiset.card (nthRoots 5 y) := Multiset.toFinset_card_le _
      _ ≤ 5 := card_nthRoots 5 _
  have heq : N.image (fun x => x ^ 5) = A :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hcA : c ∈ A := by
    rw [Multiset.mem_toFinset, mem_nthRoots hm0]
    exact hc
  rw [← heq] at hcA
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hcA
  exact ⟨x, hx⟩

/-- A Vieta root passing the test labels a nonempty block, which has five terms when p ≤ X. -/
theorem vieta_block_count (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 = 1)
    {c₀ c₁ c₂ c₃ c₄ : ℕ} (hv : ElevenRootCount.vietaChecked p c₀ c₁ c₂ c₃ c₄ = true)
    {c : ℕ} (hc : c ∈ [c₀, c₁, c₂, c₃, c₄])
    (ht : ElevenRootCount.powMod p c ((p - 1) / 5) = 1) {X : ℕ} (hX : p ≤ X) :
    ((fifthBlock X p (c % p)).filter fun a => (primeNorm a.1, a.2) = (p, 1)).card = 5 := by
  have hG : (c : ZMod p) ^ 5 + 6 * (c : ZMod p) ^ 4 - 12 * (c : ZMod p) ^ 3 -
      32 * (c : ZMod p) ^ 2 + 16 * (c : ZMod p) + 32 = 0 := by
    rw [ElevenRootCount.vietaChecked_sound hv]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  have hcm : (c : ZMod p) ^ ((p - 1) / 5) = 1 := by
    have h := ElevenRootCount.powMod_spec p c ((p - 1) / 5)
    rw [ht, Nat.cast_one] at h
    exact h.symm
  obtain ⟨x, hx⟩ := exists_fifth_root h5 hcm
  have hrx : aeval x elevenIntegralPolynomial = 0 := by
    rw [ElevenRootCount.aeval_F, hx]
    exact hG
  have h := fifthBlock_count hp h5 hrx hX
  rwa [hx, ZMod.val_natCast] at h

/-! ## Step 3: uncertified counts -/

theorem card_rootSet_le_mul (hp : (14080 : ZMod p) ≠ 0) {k : ℕ}
    (hk : ∀ c : ℕ, ElevenRootCount.fifthBound p c ≤ k) :
    (ElevenRootCount.rootSet p).card ≤ k * 5 := by
  classical
  have h := Finset.card_le_mul_card_image (f := fun x : ZMod p => x ^ 5)
    (ElevenRootCount.rootSet p) k fun c _ => by
      have := ElevenRootCount.card_fibre_le hp c.val
      rw [ZMod.natCast_zmod_val] at this
      exact this.trans (hk _)
  have hc : ((ElevenRootCount.rootSet p).image fun x : ZMod p => x ^ 5).card ≤ 5 :=
    card_fifthClasses_le
  exact h.trans (Nat.mul_le_mul_left k hc)

/-- **(a)** At a good p ≢ 1 mod 5, at most five primes have norm p. -/
theorem atMostPrimes_five (hp : (14080 : ZMod p) ≠ 0) (h5 : p % 5 ≠ 1) :
    ElevenRootCount.AtMostPrimes L p 5 := by
  refine (ElevenRootCount.atMostPrimes_rootSet hp).mono ?_
  have := card_rootSet_le_mul hp (k := 1) fun c => by
    unfold ElevenRootCount.fifthBound
    rw [ite_eq_right h5]
  omega

/-- **(c)** At any good p, at most twenty-five primes have norm p. -/
theorem atMostPrimes_twentyFive (hp : (14080 : ZMod p) ≠ 0) :
    ElevenRootCount.AtMostPrimes L p 25 := by
  refine (ElevenRootCount.atMostPrimes_rootSet hp).mono ?_
  have := card_rootSet_le_mul hp (k := 5) fun c => by
    unfold ElevenRootCount.fifthBound
    split_ifs <;> omega
  omega

/-! ## Sample: p = 131 -/

instance fact_prime_131 : Fact (Nat.Prime 131) := ⟨by norm_num⟩

/-- At p = 131 (≡ 1 mod 5) only one Vieta root of G passes the fifth-power test. -/
theorem fifthCount_131 : fifthCount 131 26 37 84 117 123 = 1 := by decide +kernel

theorem vieta_131 : ElevenRootCount.vietaChecked 131 26 37 84 117 123 = true := by decide +kernel

/-- **Sample.** The primes of norm 131 contribute at least −3·w(131, 1): one group of five. -/
theorem sum_norm_lower_bound_131 (χ : ClassGroup OL →* ℤˣ) (w : ℕ → ℕ → ℝ) (hw : 0 ≤ w 131 1)
    (X : ℕ) :
    -(3 * w 131 1) ≤
      ∑ v ∈ (primesUpTo L X).filter (fun v => primeNorm v = 131),
        w (primeNorm v) 1 * signVal (χ (primeClass v)) := by
  have h := sum_norm_lower_bound_vieta (p := 131) (ElevenHeadSum.good_of_not_dvd (by norm_num))
    (by norm_num) vieta_131 χ w hw X
  rwa [fifthCount_131, Nat.cast_one, mul_one] at h

end Proofs.Beal.ElevenSplitTags
