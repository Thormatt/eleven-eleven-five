module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # The Hensel step of the chart Halving Lemma (B67)

Abstract layer of `attempts/beal/evidence/claude/b67/HALVING.md`.  `R` is a commutative ring that
is `2`-adically complete (B36's dyadic ring in the application).  A map `Δ : R × R → R × R` is a
*chart doubling* if it satisfies the two congruences (H1) and the Lipschitz bound (H2) of the memo.
For such a map every point of the coordinate set `SCoord c (n + 2)` is `Δ` of a point of
`SCoord c (n + 1)`.  Nothing here knows about the curve: that `Δ` computes squaring of chart
classes, and that the chart doubling satisfies (H1) and (H2), are hypotheses. -/

@[expose] public section

namespace Proofs.Beal.ElevenChartHalving

variable {R : Type*} [CommRing R]

/-- Hypotheses (H1) and (H2) on a doubling map in chart coordinates. -/
structure ChartDoubling (Δ₁ Δ₂ : R → R → R) : Prop where
  congr₁ : ∀ n : ℕ, 1 ≤ n → ∀ e₁ e₂ : R, (2 : R) ^ n ∣ e₁ → (2 : R) ^ n ∣ e₂ →
    (2 : R) ^ (2 * n + 1) ∣ Δ₁ e₁ e₂ - 2 * e₁
  congr₂ : ∀ n : ℕ, 1 ≤ n → ∀ e₁ e₂ : R, (2 : R) ^ n ∣ e₁ → (2 : R) ^ n ∣ e₂ →
    (2 : R) ^ (2 * n + 1) ∣ Δ₂ e₁ e₂ - (2 * e₂ + e₁ ^ 2)
  lip₁ : ∀ n j : ℕ, 1 ≤ n → n + 1 ≤ j → ∀ e₁ e₂ d₁ d₂ : R, (2 : R) ^ n ∣ e₁ → (2 : R) ^ n ∣ e₂ →
    (2 : R) ^ j ∣ d₁ → (2 : R) ^ j ∣ d₂ →
    (2 : R) ^ (j + n + 1) ∣ Δ₁ (e₁ + d₁) (e₂ + d₂) - Δ₁ e₁ e₂ - 2 * d₁
  lip₂ : ∀ n j : ℕ, 1 ≤ n → n + 1 ≤ j → ∀ e₁ e₂ d₁ d₂ : R, (2 : R) ^ n ∣ e₁ → (2 : R) ^ n ∣ e₂ →
    (2 : R) ^ j ∣ d₁ → (2 : R) ^ j ∣ d₂ →
    (2 : R) ^ (j + n + 1) ∣ Δ₂ (e₁ + d₁) (e₂ + d₂) - Δ₂ e₁ e₂ - 2 * d₂

theorem smodEq_iff_dvd (k : ℕ) (x y : R) :
    x ≡ y [SMOD (Ideal.span {(2 : R)} ^ k • ⊤ : Submodule R R)] ↔ (2 : R) ^ k ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem eq_zero_of_forall_dvd [IsHausdorff (Ideal.span {(2 : R)}) R] {x : R}
    (h : ∀ k : ℕ, (2 : R) ^ k ∣ x) : x = 0 :=
  IsHausdorff.haus' (I := Ideal.span {(2 : R)}) x fun k ↦ by
    rw [smodEq_iff_dvd]; simpa using h k

/-- A sequence whose steps are divisible by increasing powers of `2` has a limit. -/
theorem exists_limit [IsPrecomplete (Ideal.span {(2 : R)}) R] (x : ℕ → R)
    (h : ∀ k, (2 : R) ^ k ∣ x (k + 1) - x k) : ∃ L : R, ∀ k, (2 : R) ^ k ∣ L - x k := by
  have hmono : ∀ m k, m ≤ k → (2 : R) ^ m ∣ x k - x m := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have h1 : (2 : R) ^ m ∣ x (k + 1) - x k := (pow_dvd_pow 2 hmk).trans (h k)
      have : x (k + 1) - x m = (x (k + 1) - x k) + (x k - x m) := by ring
      rw [this]; exact dvd_add h1 ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(2 : R)}) x (fun {m k} hmk ↦ by
    rw [smodEq_iff_dvd]
    have := hmono m k hmk
    rw [← neg_sub]; exact (dvd_neg).mpr this)
  refine ⟨L, fun k ↦ ?_⟩
  have := (smodEq_iff_dvd k (x k) L).mp (hL k)
  rw [← neg_sub]; exact (dvd_neg).mpr this

section Hensel

variable {Δ₁ Δ₂ : R → R → R} (hΔ : ChartDoubling Δ₁ Δ₂) {n : ℕ} (hn : 1 ≤ n) (t₁ t₂ : R)

/-- The state of the iteration after `k` steps: a point of `(2ⁿR)²` whose image misses the target
by a multiple of `2^(2n+1+k)`. -/
def Approx (n : ℕ) (Δ₁ Δ₂ : R → R → R) (t₁ t₂ : R) (k : ℕ) (x : R × R) : Prop :=
  (2 : R) ^ n ∣ x.1 ∧ (2 : R) ^ n ∣ x.2 ∧ (2 : R) ^ (2 * n + 1 + k) ∣ t₁ - Δ₁ x.1 x.2 ∧
    (2 : R) ^ (2 * n + 1 + k) ∣ t₂ - Δ₂ x.1 x.2

include hΔ hn in
/-- One step `x ↦ x + (t - Δ x) / 2`. -/
theorem approx_step (k : ℕ) (x : R × R) (hx : Approx n Δ₁ Δ₂ t₁ t₂ k x) :
    ∃ x' : R × R, Approx n Δ₁ Δ₂ t₁ t₂ (k + 1) x' ∧ (2 : R) ^ (2 * n + k) ∣ x'.1 - x.1 ∧
      (2 : R) ^ (2 * n + k) ∣ x'.2 - x.2 := by
  obtain ⟨h1, h2, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hx
  set d₁ : R := 2 ^ (2 * n + k) * q₁ with hd₁
  set d₂ : R := 2 ^ (2 * n + k) * q₂ with hd₂
  have hd₁' : (2 : R) ^ (2 * n + k) ∣ d₁ := Dvd.intro _ rfl
  have hd₂' : (2 : R) ^ (2 * n + k) ∣ d₂ := Dvd.intro _ rfl
  have hnj : (2 : R) ^ n ∣ (2 : R) ^ (2 * n + k) := pow_dvd_pow 2 (by omega)
  have e1 : t₁ - Δ₁ x.1 x.2 = 2 * d₁ := by rw [hq₁, hd₁]; ring
  have e2 : t₂ - Δ₂ x.1 x.2 = 2 * d₂ := by rw [hq₂, hd₂]; ring
  have hle : 2 * n + 1 + (k + 1) ≤ 2 * n + k + n + 1 := by omega
  refine ⟨(x.1 + d₁, x.2 + d₂), ⟨dvd_add h1 (hnj.trans hd₁'), dvd_add h2 (hnj.trans hd₂'), ?_, ?_⟩,
    by simpa using hd₁', by simpa using hd₂'⟩
  · have := hΔ.lip₁ n (2 * n + k) hn (by omega) x.1 x.2 d₁ d₂ h1 h2 hd₁' hd₂'
    have h3 : t₁ - Δ₁ (x.1 + d₁) (x.2 + d₂) = -(Δ₁ (x.1 + d₁) (x.2 + d₂) - Δ₁ x.1 x.2 - 2 * d₁) := by
      linear_combination e1
    change (2 : R) ^ (2 * n + 1 + (k + 1)) ∣ t₁ - Δ₁ (x.1 + d₁) (x.2 + d₂)
    rw [h3]; exact (dvd_neg).mpr ((pow_dvd_pow 2 hle).trans this)
  · have := hΔ.lip₂ n (2 * n + k) hn (by omega) x.1 x.2 d₁ d₂ h1 h2 hd₁' hd₂'
    have h3 : t₂ - Δ₂ (x.1 + d₁) (x.2 + d₂) = -(Δ₂ (x.1 + d₁) (x.2 + d₂) - Δ₂ x.1 x.2 - 2 * d₂) := by
      linear_combination e2
    change (2 : R) ^ (2 * n + 1 + (k + 1)) ∣ t₂ - Δ₂ (x.1 + d₁) (x.2 + d₂)
    rw [h3]; exact (dvd_neg).mpr ((pow_dvd_pow 2 hle).trans this)

include hΔ hn in
/-- **Hensel step.** If `x ∈ (2ⁿR)²` and `Δ x ≡ t` modulo `2^(2n+1)`, then `t = Δ y` for some
`y ≡ x` modulo `2^(2n)`. -/
theorem exists_preimage [IsAdicComplete (Ideal.span {(2 : R)}) R] (x : R × R)
    (hx : Approx n Δ₁ Δ₂ t₁ t₂ 0 x) :
    ∃ y : R × R, Δ₁ y.1 y.2 = t₁ ∧ Δ₂ y.1 y.2 = t₂ ∧ (2 : R) ^ (2 * n) ∣ y.1 - x.1 ∧
      (2 : R) ^ (2 * n) ∣ y.2 - x.2 := by
  classical
  -- the sequence of approximations
  let step : (k : ℕ) → {x : R × R // Approx n Δ₁ Δ₂ t₁ t₂ k x} →
      {x : R × R // Approx n Δ₁ Δ₂ t₁ t₂ (k + 1) x} := fun k x ↦
    ⟨(approx_step hΔ hn t₁ t₂ k x.1 x.2).choose, (approx_step hΔ hn t₁ t₂ k x.1 x.2).choose_spec.1⟩
  let s : (k : ℕ) → {x : R × R // Approx n Δ₁ Δ₂ t₁ t₂ k x} :=
    fun k ↦ Nat.rec ⟨x, hx⟩ (fun k y ↦ step k y) k
  have hs1 : ∀ k, (2 : R) ^ (2 * n + k) ∣ (s (k + 1)).1.1 - (s k).1.1 := fun k ↦
    (approx_step hΔ hn t₁ t₂ k (s k).1 (s k).2).choose_spec.2.1
  have hs2 : ∀ k, (2 : R) ^ (2 * n + k) ∣ (s (k + 1)).1.2 - (s k).1.2 := fun k ↦
    (approx_step hΔ hn t₁ t₂ k (s k).1 (s k).2).choose_spec.2.2
  -- every term is within `2^(2n)` of the start
  have hfar1 : ∀ k, (2 : R) ^ (2 * n) ∣ (s k).1.1 - x.1 := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have : (s (k + 1)).1.1 - x.1 = ((s (k + 1)).1.1 - (s k).1.1) + ((s k).1.1 - x.1) := by ring
      rw [this]; exact dvd_add ((pow_dvd_pow 2 (by omega)).trans (hs1 k)) ih
  have hfar2 : ∀ k, (2 : R) ^ (2 * n) ∣ (s k).1.2 - x.2 := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have : (s (k + 1)).1.2 - x.2 = ((s (k + 1)).1.2 - (s k).1.2) + ((s k).1.2 - x.2) := by ring
      rw [this]; exact dvd_add ((pow_dvd_pow 2 (by omega)).trans (hs2 k)) ih
  obtain ⟨L₁, hL₁⟩ := exists_limit (fun k ↦ (s k).1.1)
    (fun k ↦ (pow_dvd_pow 2 (by omega)).trans (hs1 k))
  obtain ⟨L₂, hL₂⟩ := exists_limit (fun k ↦ (s k).1.2)
    (fun k ↦ (pow_dvd_pow 2 (by omega)).trans (hs2 k))
  -- the image of the limit is within `2^K` of the target for every large `K`
  have key : ∀ K, n + 1 ≤ K → (2 : R) ^ K ∣ t₁ - Δ₁ L₁ L₂ ∧ (2 : R) ^ K ∣ t₂ - Δ₂ L₁ L₂ := by
    intro K hK
    obtain ⟨g1, g2, g3, g4⟩ := (s K).2
    have l1 := hΔ.lip₁ n K hn hK _ _ _ _ g1 g2 (hL₁ K) (hL₂ K)
    have l2 := hΔ.lip₂ n K hn hK _ _ _ _ g1 g2 (hL₁ K) (hL₂ K)
    simp only [add_sub_cancel] at l1 l2
    have hK1 : (2 : R) ^ K ∣ (2 : R) ^ (K + n + 1) := pow_dvd_pow 2 (by omega)
    have hK2 : (2 : R) ^ K ∣ (2 : R) ^ (2 * n + 1 + K) := pow_dvd_pow 2 (by omega)
    constructor
    · have : t₁ - Δ₁ L₁ L₂ = (t₁ - Δ₁ (s K).1.1 (s K).1.2)
          - (Δ₁ L₁ L₂ - Δ₁ (s K).1.1 (s K).1.2 - 2 * (L₁ - (s K).1.1)) - 2 * (L₁ - (s K).1.1) := by
        ring
      rw [this]
      exact dvd_sub (dvd_sub (hK2.trans g3) (hK1.trans l1)) (Dvd.dvd.mul_left (hL₁ K) 2)
    · have : t₂ - Δ₂ L₁ L₂ = (t₂ - Δ₂ (s K).1.1 (s K).1.2)
          - (Δ₂ L₁ L₂ - Δ₂ (s K).1.1 (s K).1.2 - 2 * (L₂ - (s K).1.2)) - 2 * (L₂ - (s K).1.2) := by
        ring
      rw [this]
      exact dvd_sub (dvd_sub (hK2.trans g4) (hK1.trans l2)) (Dvd.dvd.mul_left (hL₂ K) 2)
  have all : ∀ k, (2 : R) ^ k ∣ t₁ - Δ₁ L₁ L₂ ∧ (2 : R) ^ k ∣ t₂ - Δ₂ L₁ L₂ := fun k ↦
    ⟨(pow_dvd_pow 2 (by omega)).trans (key (k + n + 1) (by omega)).1,
      (pow_dvd_pow 2 (by omega)).trans (key (k + n + 1) (by omega)).2⟩
  refine ⟨(L₁, L₂), ?_, ?_, ?_, ?_⟩
  · exact (sub_eq_zero.mp (eq_zero_of_forall_dvd fun k ↦ (all k).1)).symm
  · exact (sub_eq_zero.mp (eq_zero_of_forall_dvd fun k ↦ (all k).2)).symm
  · have : L₁ - x.1 = (L₁ - (s (2 * n)).1.1) + ((s (2 * n)).1.1 - x.1) := by ring
    change (2 : R) ^ (2 * n) ∣ L₁ - x.1
    rw [this]; exact dvd_add (hL₁ (2 * n)) (hfar1 (2 * n))
  · have : L₂ - x.2 = (L₂ - (s (2 * n)).1.2) + ((s (2 * n)).1.2 - x.2) := by ring
    change (2 : R) ^ (2 * n) ∣ L₂ - x.2
    rw [this]; exact dvd_add (hL₂ (2 * n)) (hfar2 (2 * n))

end Hensel

/-- The coordinate sets of B55 §5.1: `SCoord c n` is the set of `e` with `e₁ ≡ 2ⁿc` and
`e₂ ≡ 0` modulo `2ⁿ⁺¹` for `n ≥ 2`, and with `e₁ ≡ 2c`, `e₂ ≡ 2c²` modulo `4` for `n = 1`.
(`SCoord c 0` is not used.) -/
def SCoord (c : R) : ℕ → Set (R × R)
  | 0 => ∅
  | 1 => {e | (4 : R) ∣ e.1 - 2 * c ∧ (4 : R) ∣ e.2 - 2 * c ^ 2}
  | (n + 2) => {e | (2 : R) ^ (n + 3) ∣ e.1 - 2 ^ (n + 2) * c ∧ (2 : R) ^ (n + 3) ∣ e.2}

theorem two_dvd_of_mem_SCoord {c : R} {n : ℕ} {e : R × R} (he : e ∈ SCoord c (n + 1)) :
    (2 : R) ∣ e.1 ∧ (2 : R) ∣ e.2 := by
  rcases n with _ | n
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := he
    exact ⟨⟨2 * a + c, by linear_combination ha⟩, ⟨2 * b + c ^ 2, by linear_combination hb⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := he
    exact ⟨⟨2 ^ (n + 2) * a + 2 ^ (n + 1) * c, by linear_combination ha⟩,
      ⟨2 ^ (n + 2) * b, by linear_combination hb⟩⟩

/-- **Halving Lemma in coordinates.** For a chart doubling on a `2`-adically complete ring, every
point of `SCoord c (n + 2)` is the image of a point of `SCoord c (n + 1)`. -/
theorem halve_coord [IsAdicComplete (Ideal.span {(2 : R)}) R] {Δ₁ Δ₂ : R → R → R}
    (hΔ : ChartDoubling Δ₁ Δ₂) (c : R) (n : ℕ) (e : R × R) (he : e ∈ SCoord c (n + 2)) :
    ∃ x ∈ SCoord c (n + 1), Δ₁ x.1 x.2 = e.1 ∧ Δ₂ x.1 x.2 = e.2 := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := he
  -- first approximation `x₀ = (e₁/2, (e₂ - (e₁/2)²)/2)`
  set x₁ : R := 2 ^ (n + 1) * c + 2 ^ (n + 2) * p with hx₁
  set x₂ : R := 2 ^ (n + 2) * q - 2 ^ (2 * n + 1) * (c + 2 * p) ^ 2 with hx₂
  have hd1 : (2 : R) ^ (n + 1) ∣ x₁ := ⟨c + 2 * p, by rw [hx₁]; ring⟩
  have hd2 : (2 : R) ^ (n + 1) ∣ x₂ :=
    ⟨2 * q - 2 ^ n * (c + 2 * p) ^ 2, by rw [hx₂]; ring⟩
  have h1 : e.1 = 2 * x₁ := by rw [hx₁]; linear_combination hp
  have h2 : e.2 = 2 * x₂ + x₁ ^ 2 := by rw [hx₁, hx₂]; linear_combination hq
  have happ : Approx (n + 1) Δ₁ Δ₂ e.1 e.2 0 (x₁, x₂) := by
    refine ⟨hd1, hd2, ?_, ?_⟩
    · have := hΔ.congr₁ (n + 1) (by omega) x₁ x₂ hd1 hd2
      rw [h1, ← neg_sub]; exact (dvd_neg).mpr this
    · have := hΔ.congr₂ (n + 1) (by omega) x₁ x₂ hd1 hd2
      rw [h2, ← neg_sub]; exact (dvd_neg).mpr this
  obtain ⟨y, hy1, hy2, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    exists_preimage hΔ (n := n + 1) (by omega) e.1 e.2 (x₁, x₂) happ
  refine ⟨y, ?_, hy1, hy2⟩
  change y.1 - x₁ = _ at ha
  change y.2 - x₂ = _ at hb
  rcases n with _ | n
  · refine ⟨⟨a + p, ?_⟩, ⟨b + q - c ^ 2 - 2 * c * p - 2 * p ^ 2, ?_⟩⟩
    · rw [hx₁] at ha; linear_combination ha
    · rw [hx₂] at hb; linear_combination hb
  · refine ⟨⟨2 ^ (n + 1) * a + p, ?_⟩, ⟨2 ^ (n + 1) * b + q - 2 ^ n * (c + 2 * p) ^ 2, ?_⟩⟩
    · rw [hx₁] at ha; linear_combination ha
    · rw [hx₂] at hb; linear_combination hb

/-- **`halve` for classes.** If `cls` sends chart coordinates to a group `J` and squaring of
classes is computed by a chart doubling on `(2R)²`, then the images `S n = cls '' SCoord c n`
satisfy the field `halve` of `B55.LocalHalving`. -/
theorem halve_classes [IsAdicComplete (Ideal.span {(2 : R)}) R] {J : Type*} [Monoid J]
    {Δ₁ Δ₂ : R → R → R} (hΔ : ChartDoubling Δ₁ Δ₂) (cls : R × R → J)
    (hsq : ∀ e : R × R, (2 : R) ∣ e.1 → (2 : R) ∣ e.2 → cls e ^ 2 = cls (Δ₁ e.1 e.2, Δ₂ e.1 e.2))
    (c : R) :
    ∀ n : ℕ, ∀ P ∈ cls '' SCoord c (n + 2), ∃ Q ∈ cls '' SCoord c (n + 1), Q ^ 2 = P := by
  rintro n _ ⟨e, he, rfl⟩
  obtain ⟨x, hx, h1, h2⟩ := halve_coord hΔ c n e he
  refine ⟨cls x, ⟨x, hx, rfl⟩, ?_⟩
  rw [hsq x (two_dvd_of_mem_SCoord hx).1 (two_dvd_of_mem_SCoord hx).2, h1, h2]

end Proofs.Beal.ElevenChartHalving
