module

public import Proofs.Beal.ElevenHeadSum
import Mathlib.Tactic.NormNum.Prime

/-! # Upper bounds on the number of primes of a given norm (B83 tail)

`ElevenHeadSum` gives lower bounds `HasPrimes L q k` (at least `k` primes of norm `q`). For the
tail of the explicit-formula estimate we need the dual statement, `AtMostPrimes L q k`: every
finite set of height-one primes of norm `q` has at most `k` elements. It is stated for arbitrary
finite sets so that it applies directly to the filter of `primesUpTo L X` by norm
(`AtMostPrimes.card_filter`), which is the shape of the tail sum.

Three sources of upper bounds:
1. **Higher degree** (`atMostPrimes_prime_pow`). For a rational prime `p` and `f ≥ 1`, a number
   field of degree `n` has at most `n / f` primes of norm `p ^ f`, because `Σ e·f = n` over the
   primes above `p`. For the degree-25 field this gives at most `12` primes of norm `p ^ 2`.
2. **Degree one** (`atMostPrimes_of_rootRecord`). At a good prime `p`, the primes of norm `p` inject
   into the roots of `F` modulo `p` (B85). Since `F(x) = G(x ^ 5)` with
   `G(Y) = Y^5 + 6Y^4 − 12Y^3 − 32Y^2 + 16Y + 32`, a factorization `G ≡ ∏ (Y − cᵢ)` modulo `p`
   puts every root `x` of `F` on one of the curves `x ^ 5 = cᵢ`. Each fibre has at most
   `fifthBound p cᵢ` points: `1` if `p % 5 ≠ 1` (fifth powers are injective), and if `p % 5 = 1`,
   `5` or `0` according as `cᵢ ^ ((p − 1) / 5) ≡ 1` or not.
3. **Composite filter.** A divisor `1 < d < n` of `n` shows that `n` is not prime.

Items 2 and 3 share one record type `RootRecord` and one Boolean checker `rootRecordChecked`,
evaluated by `decide +kernel`. The checker never proves primality: the soundness theorem takes
`n.Prime` as a hypothesis. Modular powers use binary exponentiation by structural recursion.
-/

@[expose] public section

namespace Proofs.Beal.ElevenRootCount

open NumberField IsDedekindDomain Finset Polynomial ElevenWeilInterface ElevenResidueTags
open scoped NumberField

section General

variable {L : Type*} [Field L] [NumberField L]

variable (L) in
/-- There are at most `k` height-one primes of norm `q`: every finite set of primes of norm `q`
has at most `k` elements. -/
def AtMostPrimes (q k : ℕ) : Prop :=
  ∀ s : Finset (HeightOneSpectrum (𝓞 L)), (∀ v ∈ s, primeNorm v = q) → s.card ≤ k

theorem AtMostPrimes.mono {q k k' : ℕ} (h : AtMostPrimes L q k) (hk : k ≤ k') :
    AtMostPrimes L q k' :=
  fun s hs => (h s hs).trans hk

/-- The form used in tail sums: among the primes of norm at most `X`, at most `k` have norm `q`. -/
theorem AtMostPrimes.card_filter {q k : ℕ} (h : AtMostPrimes L q k) (X : ℕ) :
    ((primesUpTo L X).filter (fun v => primeNorm v = q)).card ≤ k :=
  h _ fun _ hv => (Finset.mem_filter.mp hv).2

/-- A prime of norm `p ^ f` lies over `p` with inertia degree `f`. -/
theorem liesOver_of_primeNorm {p f : ℕ} (hp : p.Prime) (hf : 0 < f)
    (v : HeightOneSpectrum (𝓞 L)) (hv : primeNorm v = p ^ f) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ v.asIdeal.inertiaDeg ℤ = f := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have hq : (Ideal.absNorm (Ideal.under ℤ v.asIdeal)).Prime := Nat.absNorm_under_prime v.asIdeal
  have hpow := Ideal.absNorm_pow_inertiaDeg
    (Ideal.span {((Ideal.absNorm (Ideal.under ℤ v.asIdeal) : ℕ) : ℤ)}) v.asIdeal
  have hspan : Ideal.absNorm (Ideal.span {((Ideal.absNorm (Ideal.under ℤ v.asIdeal) : ℕ) : ℤ)}) =
      Ideal.absNorm (Ideal.under ℤ v.asIdeal) := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast]
  rw [hspan, show Ideal.absNorm v.asIdeal = p ^ f from hv] at hpow
  have hg := Ideal.inertiaDeg_pos v.asIdeal ℤ
  obtain ⟨g, hg'⟩ : ∃ g, v.asIdeal.inertiaDeg ℤ = g + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hg).symm⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [hg'] at hpow
  obtain ⟨hqp, hgf⟩ := Nat.Prime.pow_inj hq hp hpow
  have hl := Int.liesOver_span_absNorm v.asIdeal
  rw [hqp] at hl
  exact ⟨hl, by omega⟩

/-- Every height-one prime has prime-power norm. -/
theorem isPrimePow_primeNorm (v : HeightOneSpectrum (𝓞 L)) : IsPrimePow (primeNorm v) := by
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have hq : (Ideal.absNorm (Ideal.under ℤ v.asIdeal)).Prime := Nat.absNorm_under_prime v.asIdeal
  have hpow := Ideal.absNorm_pow_inertiaDeg
    (Ideal.span {((Ideal.absNorm (Ideal.under ℤ v.asIdeal) : ℕ) : ℤ)}) v.asIdeal
  rw [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply,
    Int.natAbs_natCast] at hpow
  rw [isPrimePow_nat_iff]
  exact ⟨_, _, hq, Ideal.inertiaDeg_pos v.asIdeal ℤ, hpow⟩

/-- If `n` is not a prime power, there is no prime of norm `n`. -/
theorem atMostPrimes_zero_of_not_isPrimePow {n : ℕ} (hn : ¬ IsPrimePow n) :
    AtMostPrimes L n 0 := by
  intro s hs
  rw [Nat.le_zero, Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem fun v hv => hn (hs v hv ▸ isPrimePow_primeNorm v)

/-- **Higher degree.** For a rational prime `p` and `f ≥ 1` there are at most `[L : ℚ] / f`
primes of norm `p ^ f`. -/
theorem atMostPrimes_prime_pow {p f : ℕ} (hp : p.Prime) (hf : 0 < f) :
    AtMostPrimes L (p ^ f) (Module.finrank ℚ L / f) := by
  classical
  intro s hs
  have : Fact p.Prime := ⟨hp⟩
  let Q : Ideal ℤ := Ideal.span {(p : ℤ)}
  have key := fun (v : s) => liesOver_of_primeNorm hp hf v.1 (hs v.1 v.2)
  let j : s → Q.primesOver (𝓞 L) := fun v => ⟨v.1.asIdeal, v.1.isPrime, (key v).1⟩
  have hj : Function.Injective j := fun a b h =>
    Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have hsum := Ideal.sum_ramification_inertia_eq_finrank Q (𝓞 L)
  rw [RingOfIntegers.rank] at hsum
  have hle : s.card * f ≤
      ∑ P : Q.primesOver (𝓞 L), P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
    calc s.card * f = ∑ _v : s, f := by simp
      _ ≤ ∑ v : s, (j v).1.ramificationIdx ℤ * (j v).1.inertiaDeg ℤ := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [show (j v).1.inertiaDeg ℤ = f from (key v).2]
          exact Nat.le_mul_of_pos_left _ ((j v).1.ramificationIdx_pos ℤ)
      _ = ∑ P ∈ Finset.univ.image j, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
          rw [Finset.sum_image fun a _ b _ h => hj h]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Nat.le_div_iff_mul_le hf]
  omega

end General

/-! ## Kernel-cheap modular arithmetic -/

/-- Binary exponentiation modulo `p` with fuel: `acc · b ^ e` modulo `p` while `e ≤ fuel`. -/
def powModAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux p fuel (b * b % p) (e / 2) (if e % 2 = 1 then acc * b % p else acc)

/-- `b ^ e` modulo `p`, reduced to `[0, p)`. The fuel `e` is never exhausted, since the exponent
halves at every step; the number of steps is the bit length of `e`. -/
def powMod (p b e : ℕ) : ℕ := powModAux p e (b % p) e 1 % p

theorem powModAux_spec (p : ℕ) :
    ∀ fuel b e acc, e ≤ fuel → (powModAux p fuel b e acc : ZMod p) = acc * (b : ZMod p) ^ e
  | 0, b, e, acc, h => by
    obtain rfl : e = 0 := by omega
    simp [powModAux]
  | fuel + 1, b, e, acc, h => by
    rw [powModAux]
    by_cases h0 : e = 0
    · subst h0
      simp
    rw [ite_eq_right h0, powModAux_spec p fuel _ _ _ (by omega)]
    have hsq : ((b * b % p : ℕ) : ZMod p) ^ (e / 2) = (b : ZMod p) ^ (2 * (e / 2)) := by
      rw [ZMod.natCast_mod, pow_mul, Nat.cast_mul, sq]
    rw [hsq]
    by_cases h1 : e % 2 = 1
    · rw [ite_eq_left h1, ZMod.natCast_mod, Nat.cast_mul]
      conv_rhs => rw [← Nat.div_add_mod e 2, h1, pow_add, pow_one]
      ring
    · rw [ite_eq_right h1]
      conv_rhs => rw [← Nat.div_add_mod e 2, show e % 2 = 0 by omega, add_zero]

theorem powMod_spec (p b e : ℕ) : (powMod p b e : ZMod p) = (b : ZMod p) ^ e := by
  rw [powMod, ZMod.natCast_mod, powModAux_spec p e _ e 1 le_rfl, ZMod.natCast_mod,
    Nat.cast_one, one_mul]

/-! ## The quintic `G` and the roots of `F` -/

/-- `F(x) = G(x ^ 5)`. -/
theorem aeval_F {A : Type*} [CommRing A] (x : A) :
    aeval x elevenIntegralPolynomial =
      (x ^ 5) ^ 5 + 6 * (x ^ 5) ^ 4 - 12 * (x ^ 5) ^ 3 - 32 * (x ^ 5) ^ 2 + 16 * x ^ 5 + 32 := by
  rw [← ElevenArchiveNorm.minpolyCoeffs_eq]
  simp only [ElevenDenseWitness.minpolyCoeffs, ofCoeffList_cons, ofCoeffList_nil, map_add,
    map_mul, aeval_X, map_zero, map_ofNat, map_neg, map_one]
  ring

/-- The Vieta check that `G ≡ (Y − c₀)(Y − c₁)(Y − c₂)(Y − c₃)(Y − c₄)` modulo `p`: the
elementary symmetric functions of the `cᵢ` are `−6, −12, 32, 16, −32` modulo `p`. -/
def vietaChecked (p c₀ c₁ c₂ c₃ c₄ : ℕ) : Bool :=
  decide ((c₀ + c₁ + c₂ + c₃ + c₄ + 6) % p = 0) &&
  decide ((c₀ * c₁ + c₀ * c₂ + c₀ * c₃ + c₀ * c₄ + c₁ * c₂ + c₁ * c₃ + c₁ * c₄ + c₂ * c₃ +
    c₂ * c₄ + c₃ * c₄ + 12) % p = 0) &&
  decide ((c₀ * c₁ * c₂ + c₀ * c₁ * c₃ + c₀ * c₁ * c₄ + c₀ * c₂ * c₃ + c₀ * c₂ * c₄ +
    c₀ * c₃ * c₄ + c₁ * c₂ * c₃ + c₁ * c₂ * c₄ + c₁ * c₃ * c₄ + c₂ * c₃ * c₄) % p = 32 % p) &&
  decide ((c₀ * c₁ * c₂ * c₃ + c₀ * c₁ * c₂ * c₄ + c₀ * c₁ * c₃ * c₄ + c₀ * c₂ * c₃ * c₄ +
    c₁ * c₂ * c₃ * c₄) % p = 16 % p) &&
  decide ((c₀ * c₁ * c₂ * c₃ * c₄ + 32) % p = 0)

theorem vietaChecked_sound {p c₀ c₁ c₂ c₃ c₄ : ℕ} (h : vietaChecked p c₀ c₁ c₂ c₃ c₄ = true)
    (y : ZMod p) :
    y ^ 5 + 6 * y ^ 4 - 12 * y ^ 3 - 32 * y ^ 2 + 16 * y + 32 =
      (y - c₀) * (y - c₁) * (y - c₂) * (y - c₃) * (y - c₄) := by
  simp only [vietaChecked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e1 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h1)
  have e2 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h2)
  have e3 := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h3
  have e4 := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h4
  have e5 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h5)
  push_cast at e1 e2 e3 e4 e5
  linear_combination y ^ 4 * e1 - y ^ 3 * e2 + y ^ 2 * e3 - y * e4 + e5

variable {p : ℕ} [Fact p.Prime]

/-- The roots of `F` modulo `p`. -/
noncomputable def rootSet (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun r : ZMod p => aeval r elevenIntegralPolynomial = 0

theorem mem_rootSet {r : ZMod p} : r ∈ rootSet p ↔ aeval r elevenIntegralPolynomial = 0 := by
  classical
  simp [rootSet]

theorem ne_zero_of_mem_rootSet (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p} (hr : r ∈ rootSet p) :
    r ≠ 0 := by
  rintro rfl
  rw [mem_rootSet, aeval_F] at hr
  apply hp
  have h32 : (32 : ZMod p) = 0 := by simpa using hr
  rw [show (14080 : ZMod p) = 440 * 32 by norm_num, h32, mul_zero]

/-- **Degree one, step 1.** At a good prime `p` the primes of norm `p` inject into the roots of
`F` modulo `p` (B85). -/
theorem atMostPrimes_rootSet (hp : (14080 : ZMod p) ≠ 0) :
    AtMostPrimes ElevenSelmerField p (rootSet p).card := by
  classical
  intro s hs
  let t : HeightOneSpectrum (𝓞 ElevenSelmerField) → ZMod p := fun v =>
    if h : primeNorm v = p then (exists_tag_of_absNorm hp v.asIdeal h).choose else 0
  have ht : ∀ v ∈ s, aeval (t v) elevenIntegralPolynomial = 0 ∧ v.asIdeal = tagIdeal hp (t v) := by
    intro v hv
    have h := hs v hv
    simp only [t, dite_eq_left h]
    exact (exists_tag_of_absNorm hp v.asIdeal h).choose_spec
  refine Finset.card_le_card_of_injOn t ?_ ?_
  · intro v hv
    exact mem_rootSet.mpr (ht v hv).1
  · intro v hv w hw hvw
    exact HeightOneSpectrum.ext ((ht v hv).2.trans (hvw ▸ (ht w hw).2.symm))

/-- The per-fibre bound for `x ^ 5 = c`. -/
def fifthBound (p c : ℕ) : ℕ :=
  if p % 5 = 1 then (if powMod p c ((p - 1) / 5) = 1 then 5 else 0) else 1

/-- **Degree one, step 2.** The roots of `F` with `x ^ 5 = c` number at most `fifthBound p c`. -/
theorem card_fibre_le (hp : (14080 : ZMod p) ≠ 0) (c : ℕ) :
    ((rootSet p).filter fun x => x ^ 5 = (c : ZMod p)).card ≤ fifthBound p c := by
  classical
  have hpp : p.Prime := Fact.out
  have hmem : ∀ x ∈ (rootSet p).filter (fun x => x ^ 5 = (c : ZMod p)),
      x ≠ 0 ∧ x ^ 5 = (c : ZMod p) := fun x hx =>
    ⟨ne_zero_of_mem_rootSet hp (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  unfold fifthBound
  split_ifs with h5 hpow
  · calc _ ≤ (nthRoots 5 (c : ZMod p)).toFinset.card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Multiset.mem_toFinset, mem_nthRoots (by norm_num)]
          exact (hmem x hx).2
      _ ≤ Multiset.card (nthRoots 5 (c : ZMod p)) := Multiset.toFinset_card_le _
      _ ≤ 5 := card_nthRoots 5 _
  · refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_))
    intro x hx
    obtain ⟨hx0, hxc⟩ := hmem x hx
    apply hpow
    have hk : 5 * ((p - 1) / 5) = p - 1 := by omega
    have h1 : ((powMod p c ((p - 1) / 5) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [powMod_spec, ← hxc, ← pow_mul, hk, Nat.cast_one]
      exact ZMod.pow_card_sub_one_eq_one hx0
    have hlt : powMod p c ((p - 1) / 5) < p := Nat.mod_lt _ hpp.pos
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hpp.one_lt] at h1
  · refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha0, hac⟩ := hmem a ha
    obtain ⟨hb0, hbc⟩ := hmem b hb
    have hz5 : (a * b⁻¹) ^ 5 = 1 := by
      rw [mul_pow, inv_pow, hac, ← hbc, mul_inv_cancel₀ (pow_ne_zero 5 hb0)]
    have hzp : (a * b⁻¹) ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (mul_ne_zero ha0 (inv_ne_zero hb0))
    have hcop : Nat.gcd 5 (p - 1) = 1 :=
      Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by
        have := hpp.two_le
        intro hd
        omega))
    have hz := pow_gcd_eq_one.mpr ⟨hz5, hzp⟩
    rw [hcop, pow_one] at hz
    exact mul_inv_eq_one₀ hb0 |>.mp hz

/-- **Degree one.** If `G ≡ ∏ (Y − cᵢ)` modulo a good prime `p`, there are at most
`Σ fifthBound p cᵢ` primes of norm `p`. -/
theorem atMostPrimes_of_vieta (hp : (14080 : ZMod p) ≠ 0) {c₀ c₁ c₂ c₃ c₄ : ℕ}
    (h : vietaChecked p c₀ c₁ c₂ c₃ c₄ = true) :
    AtMostPrimes ElevenSelmerField p
      (fifthBound p c₀ + fifthBound p c₁ + fifthBound p c₂ + fifthBound p c₃ +
        fifthBound p c₄) := by
  classical
  refine (atMostPrimes_rootSet hp).mono ?_
  let A : ℕ → Finset (ZMod p) := fun c => (rootSet p).filter fun x => x ^ 5 = (c : ZMod p)
  have hsub : rootSet p ⊆ A c₀ ∪ A c₁ ∪ A c₂ ∪ A c₃ ∪ A c₄ := by
    intro x hx
    have h0 := mem_rootSet.mp hx
    rw [aeval_F, vietaChecked_sound h] at h0
    simp only [mul_eq_zero, sub_eq_zero] at h0
    simp only [A, Finset.mem_union, Finset.mem_filter]
    tauto
  have := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (A c₀ ∪ A c₁ ∪ A c₂ ∪ A c₃) (A c₄)
  have u2 := Finset.card_union_le (A c₀ ∪ A c₁ ∪ A c₂) (A c₃)
  have u3 := Finset.card_union_le (A c₀ ∪ A c₁) (A c₂)
  have u4 := Finset.card_union_le (A c₀) (A c₁)
  have b0 := card_fibre_le hp c₀
  have b1 := card_fibre_le hp c₁
  have b2 := card_fibre_le hp c₂
  have b3 := card_fibre_le hp c₃
  have b4 := card_fibre_le hp c₄
  simp only [A] at *
  omega

/-! ## Records and the checker -/

/-- A per-integer record: a nontrivial divisor (for composite `n`), or the five roots `cᵢ` of `G`
modulo `n` together with the claimed bound `k` (for prime `n`). -/
inductive RootRecord where
  | divisor (d : ℕ)
  | roots (c₀ c₁ c₂ c₃ c₄ k : ℕ)

/-- The bound a record certifies for the number of primes of norm `n`, when `n` is prime.

For a divisor record it is `0`, which holds only vacuously: the record shows that `n` is not
prime, and says nothing about primes of norm `n` when `n` is a prime power `p ^ f`, `f ≥ 2`
(use `eleven_atMostPrimes_prime_pow` there, and `atMostPrimes_zero_of_not_isPrimePow` when `n`
is not a prime power). Do not sum `rootRecordBound` over composite `n` as if it were a count. -/
def rootRecordBound : RootRecord → ℕ
  | .divisor _ => 0
  | .roots _ _ _ _ _ k => k

/-- The checker. A divisor record needs `1 < d < n` and `d ∣ n`. A roots record needs `n ∤ 14080`,
the Vieta identities modulo `n`, and `Σ fifthBound n cᵢ ≤ k`. -/
def rootRecordChecked (n : ℕ) : RootRecord → Bool
  | .divisor d => decide (1 < d) && decide (d < n) && decide (n % d = 0)
  | .roots c₀ c₁ c₂ c₃ c₄ k => decide (14080 % n ≠ 0) && vietaChecked n c₀ c₁ c₂ c₃ c₄ &&
      decide (fifthBound n c₀ + fifthBound n c₁ + fifthBound n c₂ + fifthBound n c₃ +
        fifthBound n c₄ ≤ k)

/-- **Composite filter.** A checked divisor record proves that `n` is not prime. -/
theorem not_prime_of_divisor {n d : ℕ} (h : rootRecordChecked n (.divisor d) = true) :
    ¬ n.Prime := by
  simp only [rootRecordChecked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro hn
  rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with rfl | rfl <;> omega

/-- **Soundness.** If the checker accepts the record for a prime `n`, there are at most
`rootRecordBound rec` primes of norm `n` in the degree-25 field. (A divisor record is
incompatible with `n` prime, so this case is vacuous.) -/
theorem atMostPrimes_of_rootRecord {n : ℕ} (hn : n.Prime) {rec : RootRecord}
    (h : rootRecordChecked n rec = true) :
    AtMostPrimes ElevenSelmerField n (rootRecordBound rec) := by
  have : Fact n.Prime := ⟨hn⟩
  cases rec with
  | divisor d => exact absurd hn (not_prime_of_divisor h)
  | roots c₀ c₁ c₂ c₃ c₄ k =>
    simp only [rootRecordChecked, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h14080, hv⟩, hk⟩ := h
    exact (atMostPrimes_of_vieta
      (ElevenHeadSum.good_of_not_dvd fun hd => h14080 (Nat.mod_eq_zero_of_dvd hd)) hv).mono hk

/-- A list of `(n, record)` pairs, all accepted by the checker. -/
def recordsChecked (rs : List (ℕ × RootRecord)) : Bool :=
  rs.all fun r => rootRecordChecked r.1 r.2

theorem atMostPrimes_of_recordsChecked {rs : List (ℕ × RootRecord)}
    (h : recordsChecked rs = true) {n : ℕ} {rec : RootRecord} (hm : (n, rec) ∈ rs)
    (hn : n.Prime) : AtMostPrimes ElevenSelmerField n (rootRecordBound rec) :=
  atMostPrimes_of_rootRecord hn (List.all_eq_true.mp h (n, rec) hm)

theorem not_prime_of_recordsChecked {rs : List (ℕ × RootRecord)}
    (h : recordsChecked rs = true) {n d : ℕ} (hm : (n, .divisor d) ∈ rs) : ¬ n.Prime :=
  not_prime_of_divisor (List.all_eq_true.mp h (n, .divisor d) hm)

/-- **Higher degree, degree-25 field.** At most `25 / f` primes of norm `p ^ f`. -/
theorem eleven_atMostPrimes_prime_pow {p f : ℕ} (hp : p.Prime) (hf : 0 < f) :
    AtMostPrimes ElevenSelmerField (p ^ f) (25 / f) := by
  simpa only [elevenSelmerField_finrank] using atMostPrimes_prime_pow (L := ElevenSelmerField) hp hf

/-- At most `12` primes of norm `p ^ 2`. -/
theorem eleven_atMostPrimes_sq {p : ℕ} (hp : p.Prime) :
    AtMostPrimes ElevenSelmerField (p ^ 2) 12 :=
  eleven_atMostPrimes_prime_pow hp (by norm_num)

/-- Sample (`p % 5 ≠ 1`): the five tag primes of norm `23` are all of them. -/
theorem eleven_atMostPrimes_twentyThree : AtMostPrimes ElevenSelmerField 23 5 :=
  atMostPrimes_of_rootRecord (rec := .roots 8 10 12 14 19 5) (by norm_num) (by decide +kernel)

/-- Sample (`p % 5 = 1`, one fifth-power fibre): at most five primes of norm `131`. -/
theorem eleven_atMostPrimes_131 : AtMostPrimes ElevenSelmerField 131 5 :=
  atMostPrimes_of_rootRecord (rec := .roots 26 37 84 117 123 5) (by norm_num) (by decide +kernel)

/-- Sample (`p % 5 = 1`, no fifth-power fibre): there is no prime of norm `331`. -/
theorem eleven_atMostPrimes_331 : AtMostPrimes ElevenSelmerField 331 0 :=
  atMostPrimes_of_rootRecord (rec := .roots 35 96 117 127 281 0) (by norm_num) (by decide +kernel)

end Proofs.Beal.ElevenRootCount
