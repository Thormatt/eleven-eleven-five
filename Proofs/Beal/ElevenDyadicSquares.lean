module

public import Proofs.Beal.ElevenDyadicDescent
public import Proofs.Beal.ElevenDyadicPrime
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination

/-! # Dyadic square classes of the degree-25 field

This file builds a proved local character at the unique dyadic prime `P = (b)` of
`L = ElevenSelmerField`. Coordinates are read modulo `b¹¹`: the valuation parity, five
bits at each odd level `1, 3, 5, 7, 9` (generators `1 + b^j t^k`), and one bit at
level 10 (generator `5`). The construction proves that these coordinates are well
defined and multiplicative, and that a vanishing character gives a square modulo every
power of `b`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Proofs.Beal.ElevenDyadicSquares

open Ideal

/-! ## Facts about a field with 32 elements -/

section Residue

variable {k : Type*} [Field k] [Fintype k] (hk : Fintype.card k = 32) (h2 : (2 : k) = 0)
include hk

theorem exists_sq (z : k) : ∃ c, c^2 = z :=
  ⟨z^16, by rw [← pow_mul]; simpa [hk] using FiniteField.pow_card z⟩

include h2 in
theorem sq_add_add_one_ne_zero (z : k) : z^2 + z + 1 ≠ 0 := by
  intro h
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  have h3 : z^3 = 1 := by linear_combination (z - 1) * h
  have h31 : z^31 = 1 := by simpa [hk] using FiniteField.pow_card_sub_one_eq_one z hz
  have h1 : z = 1 := by
    calc z = (z^3)^10 * z := by rw [h3]; ring
      _ = z^31 := by ring
      _ = 1 := h31
  subst h1
  exact one_ne_zero (by linear_combination h - h2)

/-- The additive map `c ↦ c² + εc` in characteristic two. -/
def artinSchreier (h2 : (2 : k) = 0) (ε : k) : k →+ k where
  toFun c := c^2 + ε * c
  map_zero' := by ring
  map_add' c d := by linear_combination (c * d) * h2

include h2 in
theorem level_ten (ε : k) (hε : ε ≠ 0) (a : k) :
    ∃ f : ZMod 2, ∃ c : k, a + (f.val : k) * ε^2 + ε * c + c^2 = 0 := by
  let F := artinSchreier h2 ε
  have hker : Nat.card F.ker = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨0, by simp [F, artinSchreier]⟩, ⟨ε, by
      change ε^2 + ε * ε = 0
      linear_combination ε^2 * h2⟩, ?_, ?_⟩
    · intro h
      exact hε (congrArg Subtype.val h).symm
    · ext ⟨c, hc⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
      have hc' : c * (c + ε) = 0 := by
        have : c^2 + ε * c = 0 := hc
        linear_combination this
      rcases mul_eq_zero.mp hc' with h | h
      · exact Or.inl h
      · right
        linear_combination h - ε * h2
  have hk' : Nat.card k = 32 := by rw [Nat.card_eq_fintype_card, hk]
  have hidx : F.range.index = 2 := by
    have h1 := F.ker.card_mul_index
    rw [hker, AddSubgroup.index_ker, hk'] at h1
    have h3 := F.range.card_mul_index
    rw [hk'] at h3
    have h16 : Nat.card F.range = 16 := by omega
    rw [h16] at h3
    omega
  have hnot : ε^2 ∉ F.range := by
    rintro ⟨c, hc⟩
    change c^2 + ε * c = ε^2 at hc
    apply sq_add_add_one_ne_zero hk h2 (c / ε)
    field_simp
    linear_combination hc + ε^2 * h2
  by_cases ha : a ∈ F.range
  · obtain ⟨c, hc⟩ := ha
    change c^2 + ε * c = a at hc
    refine ⟨0, c, ?_⟩
    simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]
    linear_combination hc + a * h2
  · have hs : a + ε^2 ∈ F.range := by
      rw [AddSubgroup.add_mem_iff_of_index_two hidx]
      exact iff_of_false ha hnot
    obtain ⟨c, hc⟩ := hs
    change c^2 + ε * c = a + ε^2 at hc
    refine ⟨1, c, ?_⟩
    simp only [ZMod.val_one, Nat.cast_one, one_mul]
    linear_combination hc + (a + ε^2) * h2

variable [CharP k 2] {t : k} (hT : elevenTracePolynomial t = 0)

/-- Coordinates in the basis `1, t, t², t³, t⁴`. -/
def basisSum (t : k) (v : Fin 5 → ZMod 2) : k :=
  ∑ i, ZMod.castHom (dvd_refl 2) k (v i) * t^i.val

/-- Multiplication by `t` in coordinates, from `t⁵ = t⁴ + t² + t + 1` modulo two. -/
def shiftT (v : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 := ![v 4, v 0 + v 4, v 1 + v 4, v 2, v 3 + v 4]

omit hk [Fintype k] in
include h2 hT in
theorem basisSum_shift (v : Fin 5 → ZMod 2) : basisSum t (shiftT v) = t * basisSum t v := by
  simp only [basisSum, shiftT, Fin.sum_univ_five]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl, map_add]
  unfold elevenTracePolynomial at hT
  linear_combination (-(ZMod.castHom (dvd_refl 2) k (v 4))) * hT +
    (ZMod.castHom (dvd_refl 2) k (v 4)) * (t^4 - 2*t^3 - t^2 + 2*t + 1) * h2

omit hk [Fintype k] in
theorem basisSum_zero : basisSum t 0 = 0 := by simp [basisSum]

include h2 hT in
theorem basisSum_surjective : Function.Surjective (basisSum t) := by
  intro z
  have hpow : ∀ n : ℕ, ∃ v, basisSum t v = t^n := by
    intro n
    induction n with
    | zero =>
      refine ⟨![1, 0, 0, 0, 0], ?_⟩
      simp [basisSum, Fin.sum_univ_five]
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨shiftT v, by rw [basisSum_shift h2 hT, hv, pow_succ, mul_comm]⟩
  by_cases hz : z = 0
  · exact ⟨0, by rw [hz, basisSum_zero]⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp [elevenTracePolynomial] at hT
  classical
  let u : kˣ := Units.mk0 t ht0
  have hord : orderOf u = 31 := by
    rw [← orderOf_units]
    exact ElevenGoodReduction.orderOf_trace hT h2
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, Fintype.card_units, hk]
  have hw : Units.mk0 z hz ∈ Submonoid.powers u := by
    rw [mem_powers_iff_mem_zpowers, htop]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := hw
  obtain ⟨v, hv⟩ := hpow n
  refine ⟨v, hv.trans ?_⟩
  simpa [u] using congrArg Units.val hn

include h2 hT in
theorem basisSum_injective : Function.Injective (basisSum t) := by
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨basisSum_surjective hk h2 hT, ?_⟩).1
  simp [ZMod.card, hk]

include h2 hT in
theorem basisSum_eq_zero {v : Fin 5 → ZMod 2} (h : basisSum t v = 0) : v = 0 :=
  basisSum_injective hk h2 hT (h.trans basisSum_zero.symm)

end Residue

theorem sq_eq_one (m : Multiplicative (Fin 27 → ZMod 2)) : m^2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply]
  generalize m.toAdd i = x
  revert x
  decide

/-! ## The abstract dyadic setting -/

section Ring

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Hypotheses on a domain `A`: `b` is prime with residue field of order 32, `2 = b⁵ε` with
`ε` prime to `b`, and `t` satisfies the real quintic. -/
structure Hyp (b t ε : A) : Prop where
  prime : Prime b
  maximal : (span {b}).IsMaximal
  two_eq : (2 : A) = b^5 * ε
  eps : ¬ b ∣ ε
  trace : elevenTracePolynomial t = 0
  card : Nat.card (A ⧸ span {b}) = 32

/-- The generator `1 + b^(2l+1) t^k` at the odd level `2l+1`. -/
def gen (b t : A) (l k : Fin 5) : A := 1 + b^(2*l.val+1) * t^k.val

/-- The product of the selected odd-level generators and of `5` (level ten). -/
def G (b t : A) (e : Fin 5 → Fin 5 → ZMod 2) (f : ZMod 2) : A :=
  (∏ l, ∏ k, gen b t l k ^ (e l k).val) * 5^f.val

/-- The element `Σ vᵢ tⁱ` with binary coefficients. -/
def phiA (t : A) (v : Fin 5 → ZMod 2) : A := ∑ i, ((v i).val : A) * t^i.val

omit [IsDomain A] in
theorem dvd_iff_mk {b x : A} : b ∣ x ↔ Ideal.Quotient.mk (span {b}) x = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

@[simp] theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

omit [IsDomain A] in
theorem digit_mul {b x y d d' : A} (j : ℕ) (hx : b^(j+2) ∣ x - 1 - b^(j+1) * d)
    (hy : b^(j+2) ∣ y - 1 - b^(j+1) * d') : b^(j+2) ∣ x * y - 1 - b^(j+1) * (d + d') := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  refine ⟨q + p + b^j * d * d' + b^(j+1) * (d * q + p * d') + b^(j+2) * p * q, ?_⟩
  have hx' : x = 1 + b^(j+1) * d + b^(j+2) * p := by linear_combination hp
  have hy' : y = 1 + b^(j+1) * d' + b^(j+2) * q := by linear_combination hq
  rw [hx', hy']
  ring

omit [IsDomain A] in
theorem digit_prod {b : A} {ι : Type*} [DecidableEq ι] (s : Finset ι) (x d : ι → A) (j : ℕ)
    (h : ∀ i ∈ s, b^(j+2) ∣ x i - 1 - b^(j+1) * d i) :
    b^(j+2) ∣ (∏ i ∈ s, x i) - 1 - b^(j+1) * ∑ i ∈ s, d i := by
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact digit_mul j (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

variable {b t ε : A} (H : Hyp b t ε)
include H

omit [IsDomain A] in
/-- All residue-field facts used below, transported to divisibility statements in `A`. -/
theorem residue_facts :
    (∀ x, ¬ b ∣ x → ∃ y, b ∣ x * y - 1) ∧ (∀ x, ∃ c, b ∣ x - c^2) ∧
    (∀ x, ∃ v, b ∣ x - phiA t v) ∧ (∀ v, b ∣ phiA t v → v = 0) ∧
    (∀ x, ∃ (f : ZMod 2) (c : A), b ∣ x + (f.val : A) * ε^2 + ε * c + c^2) ∧
    (∀ c, ¬ b ∣ c^2 + ε * c + ε^2) ∧ (∀ ρ, b ∣ ρ^2 - 1 → b ∣ ρ - 1) := by
  have := H.maximal
  let _ : Field (A ⧸ span {b}) := Ideal.Quotient.field _
  let _ : Fintype (A ⧸ span {b}) :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [H.card]; decide))
  have hk : Fintype.card (A ⧸ span {b}) = 32 := by rw [← Nat.card_eq_fintype_card, H.card]
  let π := Ideal.Quotient.mk (span {b})
  have h2 : (2 : A ⧸ span {b}) = 0 := by
    rw [← map_ofNat π 2, ← dvd_iff_mk, H.two_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self b (by norm_num)) ε
  have : CharP (A ⧸ span {b}) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  have hT : elevenTracePolynomial (π t) = 0 := by
    have := congrArg π H.trace
    simpa [elevenTracePolynomial, map_ofNat] using this
  have hphi : ∀ v, π (phiA t v) = basisSum (π t) v := by
    intro v
    simp only [phiA, basisSum, map_sum, map_mul, map_pow, map_natCast]
    simp [ZMod.natCast_val, ZMod.castHom_apply]
  have hε : π ε ≠ 0 := fun h ↦ H.eps (dvd_iff_mk.mpr h)
  have lift : ∀ z : A ⧸ span {b}, ∃ c : A, π c = z := Ideal.Quotient.mk_surjective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : π x ≠ 0 := fun h ↦ hx (dvd_iff_mk.mpr h)
    obtain ⟨y, hy⟩ := lift (π x)⁻¹
    refine ⟨y, dvd_iff_mk.mpr ?_⟩
    rw [map_sub, map_mul, hy, map_one, mul_inv_cancel₀ hx', sub_self]
  · intro x
    obtain ⟨c0, hc0⟩ := exists_sq hk (π x)
    obtain ⟨c, rfl⟩ := lift c0
    exact ⟨c, dvd_iff_mk.mpr (by rw [map_sub, map_pow, hc0, sub_self])⟩
  · intro x
    obtain ⟨v, hv⟩ := basisSum_surjective hk h2 hT (π x)
    exact ⟨v, dvd_iff_mk.mpr (by rw [map_sub, hphi, hv, sub_self])⟩
  · intro v hv
    exact basisSum_eq_zero hk h2 hT (by rw [← hphi]; exact dvd_iff_mk.mp hv)
  · intro x
    obtain ⟨f, c0, hc⟩ := level_ten hk h2 (π ε) hε (π x)
    obtain ⟨c, rfl⟩ := lift c0
    refine ⟨f, c, dvd_iff_mk.mpr ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast]
    exact hc
  · intro c hc
    have h := dvd_iff_mk.mp hc
    simp only [map_add, map_mul, map_pow] at h
    apply sq_add_add_one_ne_zero hk h2 (π c / π ε)
    field_simp
    linear_combination h
  · intro ρ hρ
    have h := dvd_iff_mk.mp hρ
    simp only [map_sub, map_pow, map_one] at h
    apply dvd_iff_mk.mpr
    rw [map_sub, map_one]
    apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    linear_combination h + (1 - π ρ) * h2

theorem inv_mod {x : A} (hx : ¬ b ∣ x) : ∃ y, b ∣ x * y - 1 := (residue_facts H).1 x hx
theorem sqrt_mod (x : A) : ∃ c, b ∣ x - c^2 := (residue_facts H).2.1 x
theorem span_mod (x : A) : ∃ v, b ∣ x - phiA t v := (residue_facts H).2.2.1 x
theorem indep_mod {v : Fin 5 → ZMod 2} (h : b ∣ phiA t v) : v = 0 := (residue_facts H).2.2.2.1 v h
theorem level10_mod (x : A) : ∃ (f : ZMod 2) (c : A), b ∣ x + (f.val : A) * ε^2 + ε * c + c^2 :=
  (residue_facts H).2.2.2.2.1 x
theorem no_cube_mod (c : A) : ¬ b ∣ c^2 + ε * c + ε^2 := (residue_facts H).2.2.2.2.2.1 c
theorem one_mod {ρ : A} (h : b ∣ ρ^2 - 1) : b ∣ ρ - 1 := (residue_facts H).2.2.2.2.2.2 ρ h

omit [IsDomain A] in
theorem b_dvd_two : b ∣ (2 : A) :=
  H.two_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self b (by norm_num)) ε

omit [IsDomain A] in
theorem four_eq : (4 : A) = b^10 * ε^2 := by
  rw [show (4 : A) = 2 * 2 by norm_num, H.two_eq]
  ring

omit [IsDomain A] in
theorem ndvd_of_dvd_sub_one {x : A} (h : b ∣ x - 1) : ¬ b ∣ x := by
  intro hx
  exact H.prime.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub hx h))

theorem dvd_of_pow_succ_dvd (J : ℕ) {d : A} (h : b^(J+1) ∣ b^J * d) : b ∣ d := by
  rw [pow_succ] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero J H.prime.ne_zero)).mp h

/-- The leading digit of a product of generators at its lowest odd level. -/
theorem G_digit (e : Fin 5 → Fin 5 → ZMod 2) (f : ZMod 2) (l0 : Fin 5)
    (he : ∀ l, l < l0 → e l = 0) :
    b^(2*l0.val+1+1) ∣ G b t e f - 1 - b^(2*l0.val+1) * phiA t (e l0) := by
  have hl0 := l0.isLt
  have hX : ∀ l ∈ (Finset.univ : Finset (Fin 5)),
      b^(2*l0.val+2) ∣ (∏ k, gen b t l k ^ (e l k).val) - 1 -
        b^(2*l0.val+1) * (if l = l0 then phiA t (e l0) else 0) := by
    intro l _
    rcases lt_trichotomy l l0 with hlt | heq | hgt
    · simp [he l hlt, hlt.ne]
    · rw [ite_eq_left heq, heq]
      unfold phiA
      apply digit_prod Finset.univ _ (fun k ↦ ((e l0 k).val : A) * t^k.val) (2*l0.val)
      intro k _
      rcases zmod2_cases (e l0 k) with h | h
      · simp [h]
      · simp only [h, zmod2_val_one, pow_one, Nat.cast_one, one_mul, gen]
        convert dvd_zero (b^(2*l0.val+2)) using 1
        ring
    · have hv : l0.val < l.val := hgt
      simp only [hgt.ne', ite_false, mul_zero, sub_zero]
      have := digit_prod (b := b) Finset.univ (fun k ↦ gen b t l k ^ (e l k).val) (fun _ ↦ 0)
        (2*l0.val) ?_
      · simpa using this
      intro k _
      rcases zmod2_cases (e l k) with h | h
      · simp [h]
      · simp only [h, ZMod.val_one, pow_one, gen, mul_zero, sub_zero, add_sub_cancel_left]
        exact dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _
  have hprod := digit_prod Finset.univ _ _ (2*l0.val) hX
  rw [Finset.sum_ite_eq' Finset.univ l0, ite_eq_left (Finset.mem_univ _)] at hprod
  have h5 : b^(2*l0.val+2) ∣ (5 : A)^f.val - 1 - b^(2*l0.val+1) * 0 := by
    rcases zmod2_cases f with h | h
    · simp [h]
    · simp only [h, ZMod.val_one, pow_one, mul_zero, sub_zero]
      rw [show (5:A) - 1 = 4 by norm_num, four_eq H]
      exact dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _
  simpa [G] using digit_mul (2*l0.val) hprod h5

/-- The shape of `ρ² - 1` for a principal unit `ρ`. -/
theorem square_shape {ρ : A} (h1 : b ∣ ρ - 1) :
    b^5 ∣ ρ - 1 ∨ ∃ i, 1 ≤ i ∧ i ≤ 4 ∧ b^(2*i) ∣ ρ^2 - 1 ∧ ¬ b^(2*i+1) ∣ ρ^2 - 1 := by
  by_cases h5 : b^5 ∣ ρ - 1
  · exact Or.inl h5
  right
  have key : ∀ i, 1 ≤ i → i ≤ 4 → b^i ∣ ρ - 1 → ¬ b^(i+1) ∣ ρ - 1 →
      b^(2*i) ∣ ρ^2 - 1 ∧ ¬ b^(2*i+1) ∣ ρ^2 - 1 := by
    intro i hi1 hi4 hd hnd
    obtain ⟨w, hw⟩ := hd
    have hw' : ¬ b ∣ w := by
      rintro ⟨w', rfl⟩
      exact hnd ⟨w', by rw [hw, pow_succ]; ring⟩
    obtain ⟨m, hm⟩ : ∃ m, i + m = 5 := ⟨5 - i, by omega⟩
    have hsq : ρ^2 - 1 = b^(2*i) * (w^2 + b^m * ε * w) := by
      have hρ : ρ = 1 + b^i * w := by linear_combination hw
      have h2 := H.two_eq
      rw [← hm, pow_add] at h2
      rw [hρ]
      linear_combination (b^i * w) * h2
    refine ⟨⟨_, hsq⟩, ?_⟩
    rintro ⟨z, hz⟩
    apply hw'
    have hdiv : b ∣ w^2 + b^m * ε * w := by
      have h' : b^(2*i) * (w^2 + b^m * ε * w) = b^(2*i) * (b * z) := by
        rw [← hsq, hz]
        ring
      exact ⟨z, mul_left_cancel₀ (pow_ne_zero _ H.prime.ne_zero) h'⟩
    have hb2 : b ∣ w^2 := by
      have := dvd_sub hdiv
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self b (by omega : m ≠ 0)) ε) w)
      simpa using this
    exact H.prime.dvd_of_dvd_pow hb2
  by_cases h2 : b^2 ∣ ρ - 1
  · by_cases h3 : b^3 ∣ ρ - 1
    · by_cases h4 : b^4 ∣ ρ - 1
      · exact ⟨4, by norm_num, le_rfl, key 4 (by norm_num) le_rfl h4 h5⟩
      · exact ⟨3, by norm_num, by norm_num, key 3 (by norm_num) (by norm_num) h3 h4⟩
    · exact ⟨2, by norm_num, by norm_num, key 2 (by norm_num) (by norm_num) h2 h3⟩
  · exact ⟨1, le_rfl, by norm_num, key 1 le_rfl (by norm_num) (by simpa using h1) h2⟩

omit [IsDomain A] in
theorem sq_sub_one_of_pow_five {ρ c : A} (hc : ρ - 1 = b^5 * c) :
    ρ^2 - 1 = b^10 * (ε * c + c^2) := by
  have hρ : ρ = 1 + b^5 * c := by linear_combination hc
  rw [hρ]
  linear_combination (b^5 * c) * H.two_eq

/-- A square cannot have an odd leading level below ten. -/
theorem square_digit_odd {ρ d : A} (J : ℕ) (hJ : J % 2 = 1) (hJ9 : J ≤ 9)
    (h : b^(J+1) ∣ ρ^2 - 1 - b^J * d) : b ∣ d := by
  have hb1 : b ∣ ρ^2 - 1 := by
    have := dvd_add (dvd_trans (dvd_pow_self b (by omega)) h)
      (dvd_mul_of_dvd_left (dvd_pow_self b (by omega : J ≠ 0)) d)
    simpa using this
  rcases square_shape H (one_mod H hb1) with h5 | ⟨i, hi1, hi4, hdi, hndi⟩
  · obtain ⟨c, hc⟩ := h5
    have h10 : b^10 ∣ ρ^2 - 1 := ⟨_, sq_sub_one_of_pow_five H hc⟩
    have := dvd_sub (dvd_trans (pow_dvd_pow b (by omega)) h10) h
    exact dvd_of_pow_succ_dvd H J (by simpa using this)
  · by_cases hle : 2*i+1 ≤ J
    · exfalso
      apply hndi
      have := dvd_add (dvd_trans (pow_dvd_pow b (by omega : 2*i+1 ≤ J+1)) h)
        (dvd_mul_of_dvd_left (pow_dvd_pow b hle) d)
      simpa using this
    · have := dvd_sub (dvd_trans (pow_dvd_pow b (by omega : J+1 ≤ 2*i)) hdi) h
      exact dvd_of_pow_succ_dvd H J (by simpa using this)

/-- **Independence.** No nontrivial product of the 26 unit generators is a square modulo `b¹¹`. -/
theorem G_square_eq_zero (e : Fin 5 → Fin 5 → ZMod 2) (f : ZMod 2) (ρ : A)
    (h : b^11 ∣ G b t e f - ρ^2) : e = 0 ∧ f = 0 := by
  have he : ∀ n, ∀ l : Fin 5, l.val = n → e l = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl
      by_contra hne
      have hlow : ∀ l', l' < l → e l' = 0 := fun l' hl' ↦ ih l'.val (hl ▸ hl') l' rfl
      have hd := G_digit H e f l hlow
      have hl5 := l.isLt
      have h' : b^(2*l.val+1+1) ∣ ρ^2 - 1 - b^(2*l.val+1) * phiA t (e l) := by
        have := dvd_sub (dvd_trans (pow_dvd_pow b (by omega)) h) hd
        rw [← dvd_neg]
        convert this using 1
        ring
      exact hne (indep_mod H (square_digit_odd H (2*l.val+1) (by omega) (by omega) h'))
  have he0 : e = 0 := funext fun l ↦ he l.val l rfl
  refine ⟨he0, ?_⟩
  rcases zmod2_cases f with hf | hf
  · exact hf
  exfalso
  subst he0 hf
  have hG : G b t 0 1 = 5 := by simp [G]
  rw [hG] at h
  have h10 : b^10 ∣ ρ^2 - 1 := by
    rw [show ρ^2 - 1 = 4 - (5 - ρ^2) by ring, four_eq H]
    exact dvd_sub (dvd_mul_right _ _) (dvd_trans (pow_dvd_pow b (by norm_num)) h)
  rcases square_shape H (one_mod H (dvd_trans (dvd_pow_self b (by norm_num)) h10)) with
    h5 | ⟨i, hi1, hi4, _, hndi⟩
  · obtain ⟨c, hc⟩ := h5
    apply no_cube_mod H c
    have hexp : (5:A) - ρ^2 = b^10 * (ε^2 - ε * c - c^2) := by
      have := sq_sub_one_of_pow_five H hc
      linear_combination -this + four_eq H
    rw [hexp] at h
    have hb : b ∣ ε^2 - ε * c - c^2 := dvd_of_pow_succ_dvd H 10 h
    have := dvd_sub (dvd_mul_of_dvd_left (b_dvd_two H) (ε^2)) hb
    convert this using 1
    ring
  · exact hndi (dvd_trans (pow_dvd_pow b (by omega)) h10)

omit H in
theorem zmod2_eq_of_add_eq_zero : ∀ {a c : ZMod 2}, a + c = 0 → a = c := by decide

omit [IsDomain A] H in
theorem pow_val_mul_pow_val (x : A) (a c : ZMod 2) :
    x^a.val * x^c.val = x^(a + c).val * (x^(a.val * c.val))^2 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
    simp [sq]

omit H [IsDomain A] in
theorem one_mod_of_dvd {x : A} (h : b ∣ x - 1) : Ideal.Quotient.mk (span {b}) x = 1 := by
  have := dvd_iff_mk.mp h
  rwa [map_sub, map_one, sub_eq_zero] at this

omit H [IsDomain A] in
theorem dvd_of_one_mod {x : A} (h : Ideal.Quotient.mk (span {b}) x = 1) : b ∣ x - 1 := by
  apply dvd_iff_mk.mpr
  rw [map_sub, map_one, h, sub_self]

omit H in
theorem gen_one_mod (l k : Fin 5) : Ideal.Quotient.mk (span {b}) (gen b t l k) = 1 :=
  one_mod_of_dvd ⟨b^(2*l.val) * t^k.val, by simp only [gen]; ring⟩

theorem five_one_mod : Ideal.Quotient.mk (span {b}) (5 : A) = 1 :=
  one_mod_of_dvd ⟨b^9 * ε^2, by rw [show (5:A) - 1 = 4 by norm_num, four_eq H]; ring⟩

theorem G_one_mod (e : Fin 5 → Fin 5 → ZMod 2) (f : ZMod 2) : b ∣ G b t e f - 1 := by
  apply dvd_of_one_mod
  simp [G, map_prod, gen_one_mod, five_one_mod H]

omit [IsDomain A] H in
theorem G_zero : G b t 0 0 = 1 := by simp [G]

/-- Products of generators multiply up to a square prime to `b`. -/
theorem G_mul (e e' : Fin 5 → Fin 5 → ZMod 2) (f f' : ZMod 2) :
    ∃ h : A, ¬ b ∣ h ∧ G b t e f * G b t e' f' = G b t (e + e') (f + f') * h^2 := by
  refine ⟨(∏ l, ∏ k, gen b t l k ^ ((e l k).val * (e' l k).val)) * 5^(f.val * f'.val), ?_, ?_⟩
  · apply ndvd_of_dvd_sub_one H
    apply dvd_of_one_mod
    simp [map_prod, gen_one_mod, five_one_mod H]
  · calc G b t e f * G b t e' f' =
          (∏ l, ∏ k, (gen b t l k ^ (e l k).val * gen b t l k ^ (e' l k).val)) *
            (5^f.val * 5^f'.val) := by
          simp only [G, Finset.prod_mul_distrib]
          ring
      _ = (∏ l, ∏ k, (gen b t l k ^ (e l k + e' l k).val *
            (gen b t l k ^ ((e l k).val * (e' l k).val))^2)) *
            (5^(f + f').val * (5^(f.val * f'.val))^2) := by
          simp only [pow_val_mul_pow_val]
      _ = _ := by
          simp only [G, Finset.prod_mul_distrib, Finset.prod_pow, Pi.add_apply]
          ring

/-- One step of the filtration algorithm. -/
theorem peel_step (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 10) (Y : A) (hY : b^j ∣ Y - 1) :
    ∃ e f s, ¬ b ∣ s ∧ b^(j+1) ∣ Y * G b t e f * s^2 - 1 := by
  obtain ⟨d, hd⟩ := hY
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · -- even level 2i
    by_cases hi : i ≤ 4
    · obtain ⟨c, hc⟩ := sqrt_mod H d
      refine ⟨0, 0, 1 + b^i * c, ndvd_of_dvd_sub_one H ⟨b^(i-1) * c, ?_⟩, ?_⟩
      · rw [add_sub_cancel_left, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      · rw [G_zero, mul_one]
        have hY : Y = 1 + b^(2*i) * d := by linear_combination hd
        have key : Y * (1 + b^i * c)^2 - 1 = b^(2*i) * (d + c^2) + 2 * b^i * c * (1 + b^(2*i) * d) +
            b^(4*i) * (c^2 * d) := by
          rw [hY]; ring
        rw [key]
        refine dvd_add (dvd_add ?_ ?_) ?_
        · rw [pow_succ]
          apply mul_dvd_mul_left
          have := dvd_add hc (dvd_mul_of_dvd_left (b_dvd_two H) (c^2))
          convert this using 1
          ring
        · rw [H.two_eq]
          have : b^5 * ε * b^i * c * (1 + b^(2*i) * d) = b^(5+i) * (ε * c * (1 + b^(2*i) * d)) := by
            ring
          rw [this]
          exact dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _
        · exact dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _
    · -- level ten
      have hi5 : i = 5 := by omega
      subst hi5
      obtain ⟨f, c, hfc⟩ := level10_mod H d
      refine ⟨0, f, 1 + b^5 * c, ndvd_of_dvd_sub_one H ⟨b^4 * c, by ring⟩, ?_⟩
      have hY : Y = 1 + b^10 * d := by linear_combination hd
      have hs := sq_sub_one_of_pow_five H (ρ := 1 + b^5 * c) (c := c) (by ring)
      have h5 : (5 : A)^f.val = 1 + b^10 * ((f.val : A) * ε^2) := by
        rcases zmod2_cases f with rfl | rfl
        · simp
        · simp only [zmod2_val_one, pow_one, Nat.cast_one, one_mul]
          linear_combination four_eq H
      have hG : G b t 0 f = 5^f.val := by simp [G]
      rw [hG]
      have key : Y * 5^f.val * (1 + b^5 * c)^2 - 1 =
          b^10 * (d + (f.val : A) * ε^2 + ε * c + c^2) +
          b^20 * (d * ((f.val : A) * ε^2) + d * (ε * c + c^2) + (f.val : A) * ε^2 * (ε * c + c^2)) +
          b^30 * (d * ((f.val : A) * ε^2) * (ε * c + c^2)) := by
        rw [hY, h5, show (1 + b^5 * c)^2 = 1 + b^10 * (ε * c + c^2) by linear_combination hs]
        ring
      rw [key]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · rw [show 2 * 5 + 1 = 10 + 1 from rfl, pow_succ]
        exact mul_dvd_mul_left _ hfc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow b (by norm_num)) _
      · exact dvd_mul_of_dvd_left (pow_dvd_pow b (by norm_num)) _
  · -- odd level 2i+1
    have hi : i ≤ 4 := by omega
    let l0 : Fin 5 := ⟨i, by omega⟩
    obtain ⟨v, hv⟩ := span_mod H d
    let e : Fin 5 → Fin 5 → ZMod 2 := fun l ↦ if l = l0 then v else 0
    have he : ∀ l, l < l0 → e l = 0 := fun l hl ↦ ite_eq_right hl.ne
    have hd' := G_digit H e 0 l0 he
    simp only [e, ite_eq_left rfl] at hd'
    refine ⟨e, 0, 1, ndvd_of_dvd_sub_one H (by simp), ?_⟩
    rw [one_pow, mul_one]
    have hY : b^(2*i+2) ∣ Y - 1 - b^(2*i+1) * d := ⟨0, by linear_combination hd⟩
    have hm := digit_mul (2*i) hY hd'
    have hb : b ∣ d + phiA t v := by
      have := dvd_add hv (dvd_mul_of_dvd_left (b_dvd_two H) (phiA t v))
      convert this using 1
      ring
    have hb' : b^(2*i+2) ∣ b^(2*i+1) * (d + phiA t v) := by
      rw [pow_succ]
      exact mul_dvd_mul_left _ hb
    have := dvd_add hm hb'
    convert this using 1
    ring

/-- **Existence.** Every unit has coordinates: it is a product of generators times a square,
modulo `b¹¹`. -/
theorem exists_unit_coord (y : A) (hy : ¬ b ∣ y) :
    ∃ e f σ, ¬ b ∣ σ ∧ b^11 ∣ y * G b t e f * σ^2 - 1 := by
  have reach : ∀ j, 1 ≤ j → j ≤ 11 → ∃ e f σ, ¬ b ∣ σ ∧ b^j ∣ y * G b t e f * σ^2 - 1 := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · obtain ⟨z, hz⟩ := inv_mod H hy
        obtain ⟨σ, hσ⟩ := sqrt_mod H z
        refine ⟨0, 0, σ, ?_, ?_⟩
        · intro hb
          apply hy
          have h1 : b ∣ y * σ^2 - 1 := by
            have := dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr hσ) y) hz
            convert this using 1
            ring
          exact absurd (dvd_mul_of_dvd_right (dvd_pow hb two_ne_zero) y) (ndvd_of_dvd_sub_one H h1)
        · rw [G_zero, mul_one, pow_one]
          have := dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr hσ) y) hz
          convert this using 1
          ring
      · obtain ⟨e, f, σ, hσ, hdiv⟩ := ih hpos (by omega)
        obtain ⟨e', f', s, hs, hdiv'⟩ := peel_step H j hpos (by omega) _ hdiv
        obtain ⟨h, hh, hG⟩ := G_mul H e e' f f'
        refine ⟨e + e', f + f', σ * s * h, ?_, ?_⟩
        · intro hb
          rcases H.prime.dvd_or_dvd hb with hb | hb
          · rcases H.prime.dvd_or_dvd hb with hb | hb
            · exact hσ hb
            · exact hs hb
          · exact hh hb
        · convert hdiv' using 1
          linear_combination (y * σ^2 * s^2) * hG.symm
  exact reach 11 (by norm_num) le_rfl

/-! ### Coordinates of nonzero elements -/

/-- `y` (prime to `b`) has unit coordinates `(e, f)`. -/
def IsUnitCoord (b t y : A) (e : Fin 5 → Fin 5 → ZMod 2) (f : ZMod 2) : Prop :=
  ∃ σ, ¬ b ∣ σ ∧ b^11 ∣ y * G b t e f * σ^2 - 1

/-- `a = bⁿ y` with `y` prime to `b` of unit coordinates `(e, f)`. -/
def IsCoord (b t a : A) (n : ℕ) (e : Fin 5 → Fin 5 → ZMod 2) (f : ZMod 2) : Prop :=
  ∃ y, a = b^n * y ∧ ¬ b ∣ y ∧ IsUnitCoord b t y e f

theorem unitCoord_unique {y : A} {e e' : Fin 5 → Fin 5 → ZMod 2} {f f' : ZMod 2}
    (h1 : IsUnitCoord b t y e f) (h2 : IsUnitCoord b t y e' f') : e = e' ∧ f = f' := by
  obtain ⟨σ, -, hσ⟩ := h1
  obtain ⟨σ', -, hσ'⟩ := h2
  obtain ⟨h, -, hG⟩ := G_mul H e e' f f'
  let ψ := Ideal.Quotient.mk (span {b^11})
  have e1 : ψ (y * G b t e f * σ^2) = 1 := one_mod_of_dvd hσ
  have e2 : ψ (y * G b t e' f' * σ'^2) = 1 := one_mod_of_dvd hσ'
  set w := ψ (y * σ * σ' * h)
  set g := ψ (G b t (e + e') (f + f'))
  have hw : w^2 * g = 1 := by
    have : ψ ((y * G b t e f * σ^2) * (y * G b t e' f' * σ'^2)) = w^2 * g := by
      simp only [w, g, ← map_pow, ← map_mul]
      congr 1
      linear_combination (y^2 * σ^2 * σ'^2) * hG
    rw [← this, map_mul, e1, e2, one_mul]
  obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (w * g)
  have hsq : b^11 ∣ G b t (e + e') (f + f') - ρ^2 := by
    apply dvd_iff_mk.mpr
    change ψ _ = 0
    rw [map_sub, map_pow, hρ]
    linear_combination (-g) * hw
  obtain ⟨he, hf⟩ := G_square_eq_zero H _ _ ρ hsq
  refine ⟨funext fun l ↦ funext fun k ↦ zmod2_eq_of_add_eq_zero ?_, zmod2_eq_of_add_eq_zero hf⟩
  exact congrFun (congrFun he l) k

theorem val_unique {n n' : ℕ} {y y' : A} (hy : ¬ b ∣ y) (hy' : ¬ b ∣ y')
    (h : b^n * y = b^n' * y') : n = n' := by
  have hb := H.prime.ne_zero
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · exfalso
    apply hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨b^m * y', mul_left_cancel₀ (pow_ne_zero n hb) ?_⟩
    rw [h]
    ring
  · exact heq
  · exfalso
    apply hy'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    refine ⟨b^m * y, mul_left_cancel₀ (pow_ne_zero n' hb) ?_⟩
    rw [← h]
    ring

theorem coord_unique {a : A} {n n' : ℕ} {e e' : Fin 5 → Fin 5 → ZMod 2} {f f' : ZMod 2}
    (h1 : IsCoord b t a n e f) (h2 : IsCoord b t a n' e' f') : n = n' ∧ e = e' ∧ f = f' := by
  obtain ⟨y, rfl, hy, hu⟩ := h1
  obtain ⟨y', hyy, hy', hu'⟩ := h2
  have hn := val_unique H hy hy' hyy
  subst hn
  have : y = y' := mul_left_cancel₀ (pow_ne_zero n H.prime.ne_zero) hyy
  subst this
  exact ⟨rfl, unitCoord_unique H hu hu'⟩

theorem coord_exists [WfDvdMonoid A] {a : A} (ha : a ≠ 0) : ∃ n e f, IsCoord b t a n e f := by
  obtain ⟨y, hay, hy⟩ := (FiniteMultiplicity.of_prime_left H.prime ha).exists_eq_pow_mul_and_not_dvd
  obtain ⟨e, f, σ, hσ, hd⟩ := exists_unit_coord H y hy
  exact ⟨_, e, f, y, hay, hy, σ, hσ, hd⟩

theorem coord_mul {a a' : A} {n n' : ℕ} {e e' : Fin 5 → Fin 5 → ZMod 2} {f f' : ZMod 2}
    (h1 : IsCoord b t a n e f) (h2 : IsCoord b t a' n' e' f') :
    IsCoord b t (a * a') (n + n') (e + e') (f + f') := by
  obtain ⟨y, rfl, hy, σ, hσ, hd⟩ := h1
  obtain ⟨y', rfl, hy', σ', hσ', hd'⟩ := h2
  obtain ⟨h, hh, hG⟩ := G_mul H e e' f f'
  refine ⟨y * y', by ring, ?_, σ * σ' * h, ?_, ?_⟩
  · intro hb
    rcases H.prime.dvd_or_dvd hb with hb | hb
    · exact hy hb
    · exact hy' hb
  · intro hb
    rcases H.prime.dvd_or_dvd hb with hb | hb
    · rcases H.prime.dvd_or_dvd hb with hb | hb
      · exact hσ hb
      · exact hσ' hb
    · exact hh hb
  · have := dvd_add (dvd_mul_of_dvd_left hd (y' * G b t e' f' * σ'^2)) hd'
    convert this using 1
    linear_combination (y * y' * σ^2 * σ'^2) * hG.symm

omit [IsDomain A] in
theorem coord_one : IsCoord b t (1 : A) 0 0 0 :=
  ⟨1, by simp, ndvd_of_dvd_sub_one H (by simp), 1, ndvd_of_dvd_sub_one H (by simp),
    by simp [G_zero]⟩

/-- A certificate `a G(e,f) σ² ≡ bⁿ (mod bⁿ⁺¹¹)` determines the coordinates of `a`. -/
theorem coord_of_cert {a σ : A} {n : ℕ} {e : Fin 5 → Fin 5 → ZMod 2} {f : ZMod 2}
    (hσ : ¬ b ∣ σ) (h : b^(n+11) ∣ a * G b t e f * σ^2 - b^n) : IsCoord b t a n e f := by
  have hGσ : ¬ b ∣ G b t e f * σ^2 := by
    intro hb
    rcases H.prime.dvd_or_dvd hb with hb | hb
    · exact ndvd_of_dvd_sub_one H (G_one_mod H e f) hb
    · exact hσ (H.prime.dvd_of_dvd_pow hb)
  have hn : b^n ∣ a * (G b t e f * σ^2) := by
    have := dvd_add (dvd_trans (pow_dvd_pow b (by omega)) h) (dvd_refl (b^n))
    rw [sub_add_cancel, mul_assoc] at this
    exact this
  obtain ⟨y, rfl⟩ := H.prime.pow_dvd_of_dvd_mul_right n hGσ hn
  obtain ⟨q, hq⟩ := h
  have hy1 : y * G b t e f * σ^2 - 1 = b^11 * q := by
    apply mul_left_cancel₀ (pow_ne_zero n H.prime.ne_zero)
    linear_combination hq
  refine ⟨y, rfl, ?_, σ, hσ, ⟨q, hy1⟩⟩
  intro hb
  exact ndvd_of_dvd_sub_one H ⟨q * b^10, by rw [hy1]; ring⟩
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)

omit [IsDomain A] in
/-- Coordinates only depend on the class modulo `bⁿ⁺¹¹`. -/
theorem coord_congr {a a' : A} {n : ℕ} {e : Fin 5 → Fin 5 → ZMod 2} {f : ZMod 2}
    (h : IsCoord b t a n e f) (h' : b^(n+11) ∣ a' - a) : IsCoord b t a' n e f := by
  obtain ⟨y, rfl, hy, σ, hσ, hd⟩ := h
  obtain ⟨w, hw⟩ := h'
  refine ⟨y + b^11 * w, by rw [pow_add] at hw; linear_combination hw, ?_, σ, hσ, ?_⟩
  · intro hb
    exact hy (by simpa using dvd_sub hb (dvd_mul_of_dvd_left (dvd_pow_self b (by norm_num : (11 : ℕ) ≠ 0)) w))
  · have := dvd_add hd (dvd_mul_right (b^11) (w * G b t e f * σ^2))
    convert this using 1
    ring

/-! ### Hensel's lemma at every finite level -/

theorem isUnit_mod_pow {σ : A} (hσ : ¬ b ∣ σ) :
    ∃ τ, b^11 ∣ σ * τ - 1 := by
  obtain ⟨z, w, hz⟩ := inv_mod H hσ
  let ψ := Ideal.Quotient.mk (span {b^11})
  have hnil : IsNilpotent (ψ (b * w)) := ⟨11, by
    rw [← map_pow, mul_pow]
    exact dvd_iff_mk.mp (dvd_mul_right _ _)⟩
  have hu : IsUnit (ψ σ * ψ z) := by
    rw [← map_mul, show σ * z = b * w + 1 by linear_combination hz]
    simpa using hnil.isUnit_add_one
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.mk_surjective
    ((isUnit_of_mul_isUnit_left hu).unit⁻¹ : (A ⧸ span {b^11})ˣ).1
  refine ⟨τ, dvd_of_one_mod ?_⟩
  rw [map_mul, hτ]
  exact (isUnit_of_mul_isUnit_left hu).mul_val_inv

/-- A unit with trivial coordinates is a square modulo every power of `b`. -/
theorem sq_mod_pow {y : A} (hy : IsUnitCoord b t y 0 0) (N : ℕ) : ∃ ρ, b^N ∣ y - ρ^2 := by
  obtain ⟨σ, hσ, hd⟩ := hy
  rw [G_zero, mul_one] at hd
  obtain ⟨τ, hτ⟩ := isUnit_mod_pow H hσ
  have base : ¬ b ∣ τ ∧ b^11 ∣ y - τ^2 := by
    refine ⟨fun hb ↦ ndvd_of_dvd_sub_one H (dvd_trans (dvd_pow_self b (by norm_num)) hτ)
      (dvd_mul_of_dvd_right hb σ), ?_⟩
    have := dvd_sub (dvd_mul_of_dvd_right hd (τ^2))
      (dvd_mul_of_dvd_right hτ (y * (σ * τ + 1)))
    convert this using 1
    ring
  have step : ∀ M, ∃ ρ, ¬ b ∣ ρ ∧ b^(M+11) ∣ y - ρ^2 := by
    intro M
    induction M with
    | zero => exact ⟨τ, base⟩
    | succ M ih =>
      obtain ⟨ρ, hρ, d, hd⟩ := ih
      have hερ : ¬ b ∣ ε * ρ := fun hb ↦ (H.prime.dvd_or_dvd hb).elim H.eps hρ
      obtain ⟨z, hz⟩ := inv_mod H hερ
      refine ⟨ρ + b^(M+6) * (z * d), ?_, ?_⟩
      · intro hb
        apply hρ
        simpa using dvd_sub hb (dvd_mul_of_dvd_left (dvd_pow_self b (by omega : M + 6 ≠ 0)) (z * d))
      · have key : y - (ρ + b^(M+6) * (z * d))^2 =
            b^(M+11) * (d * (1 - ε * ρ * z)) - b^(2*M+12) * (z * d)^2 := by
          rw [show y = ρ^2 + b^(M+11) * d by linear_combination hd]
          linear_combination (-(b^(M+6) * ρ * z * d)) * H.two_eq
        rw [key]
        refine dvd_sub ?_ (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
        rw [show M + 1 + 11 = M + 11 + 1 by ring, pow_succ]
        apply mul_dvd_mul_left
        have := dvd_mul_of_dvd_right hz (-d)
        convert this using 1
        ring
  obtain ⟨ρ, -, hρ⟩ := step N
  exact ⟨ρ, dvd_trans (pow_dvd_pow b (by omega)) hρ⟩

/-! ### Packing coordinates into 27 bits -/

omit H in
/-- Bit 0 is the valuation parity, bits `1 + 5l + k` are the odd levels, bit 26 is level ten. -/
def pack (p : ZMod 2) (e : Fin 5 → Fin 5 → ZMod 2) (f : ZMod 2) : Fin 27 → ZMod 2 := fun i ↦
  if i.val = 0 then p else
    if h : i.val ≤ 25 then e ⟨(i.val - 1) / 5, by omega⟩ ⟨(i.val - 1) % 5, by omega⟩ else f

omit H in
theorem pack_add (p p' : ZMod 2) (e e' : Fin 5 → Fin 5 → ZMod 2) (f f' : ZMod 2) :
    pack (p + p') (e + e') (f + f') = pack p e f + pack p' e' f' := by
  funext i
  simp only [pack, Pi.add_apply]
  split_ifs <;> rfl

omit H in
theorem pack_zero : pack 0 0 0 = 0 := by
  funext i
  simp only [pack, Pi.zero_apply]
  split_ifs <;> rfl

omit H in
theorem pack_eq_zero {p : ZMod 2} {e : Fin 5 → Fin 5 → ZMod 2} {f : ZMod 2}
    (h : pack p e f = 0) : p = 0 ∧ e = 0 ∧ f = 0 := by
  refine ⟨by simpa [pack] using congrFun h 0, ?_, by simpa [pack] using congrFun h 26⟩
  funext l k
  have hl := l.isLt
  have hk := k.isLt
  have := congrFun h ⟨1 + 5 * l.val + k.val, by omega⟩
  simp only [pack, Pi.zero_apply] at this
  rw [ite_eq_right (by omega), dite_eq_left (by omega)] at this
  convert this using 2 <;> ext <;> simp <;> omega

/-! ### The character on `A ∖ {0}` and on the fraction field -/

variable [WfDvdMonoid A]

theorem coord_exists' {a : A} (ha : a ≠ 0) :
    ∃ p : ℕ × (Fin 5 → Fin 5 → ZMod 2) × ZMod 2, IsCoord b t a p.1 p.2.1 p.2.2 := by
  obtain ⟨n, e, f, h⟩ := coord_exists H ha
  exact ⟨(n, e, f), h⟩

open Classical in
/-- The 27 coordinates of a nonzero element of `A`. -/
noncomputable def chiA (a : A) : Multiplicative (Fin 27 → ZMod 2) :=
  if ha : a = 0 then 1 else
    Multiplicative.ofAdd (pack ((coord_exists' H ha).choose.1 : ZMod 2)
      (coord_exists' H ha).choose.2.1 (coord_exists' H ha).choose.2.2)

theorem chiA_spec {a : A} (ha : a ≠ 0) {n : ℕ} {e : Fin 5 → Fin 5 → ZMod 2} {f : ZMod 2}
    (h : IsCoord b t a n e f) : chiA H a = Multiplicative.ofAdd (pack (n : ZMod 2) e f) := by
  rw [chiA, dite_eq_right ha]
  have hs := (coord_exists' H ha).choose_spec
  generalize (coord_exists' H ha).choose = p at hs ⊢
  obtain ⟨h1, h2, h3⟩ := coord_unique H hs h
  rw [h1, h2, h3]

theorem chiA_mul {a a' : A} (ha : a ≠ 0) (ha' : a' ≠ 0) : chiA H (a * a') = chiA H a * chiA H a' := by
  obtain ⟨n, e, f, h⟩ := coord_exists H ha
  obtain ⟨n', e', f', h'⟩ := coord_exists H ha'
  rw [chiA_spec H ha h, chiA_spec H ha' h', chiA_spec H (mul_ne_zero ha ha') (coord_mul H h h'),
    ← ofAdd_add, Nat.cast_add, pack_add]

theorem chiA_one : chiA H (1 : A) = 1 := by
  rw [chiA_spec H one_ne_zero (coord_one H), Nat.cast_zero, pack_zero, ofAdd_zero]

open Classical in
/-- The character on `A` with zero sent to zero, as a monoid hom. -/
noncomputable def chiZ : A →* WithZero (Multiplicative (Fin 27 → ZMod 2)) where
  toFun a := if a = 0 then 0 else (chiA H a : WithZero _)
  map_one' := by rw [ite_eq_right one_ne_zero, chiA_one]; rfl
  map_mul' a a' := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases ha' : a' = 0
    · simp [ha']
    rw [ite_eq_right (mul_ne_zero ha ha'), ite_eq_right ha, ite_eq_right ha', chiA_mul H ha ha', WithZero.coe_mul]

variable {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

/-- Extension to the fraction field. -/
noncomputable def chiK : K →* WithZero (Multiplicative (Fin 27 → ZMod 2)) :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors A) K).lift (g := chiZ H) fun y ↦ by
    apply isUnit_iff_ne_zero.mpr
    simp [chiZ, nonZeroDivisors.coe_ne_zero y]

variable (K) in
/-- **The dyadic character** `Kˣ → F₂²⁷`, multiplicative by construction. -/
noncomputable def chi : Kˣ →* Multiplicative (Fin 27 → ZMod 2) :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp (Units.map (chiK H (K := K)))

theorem chi_algebraMap {a : A} (ha : a ≠ 0) (hK : algebraMap A K a ≠ 0) :
    chi H K (Units.mk0 (algebraMap A K a) hK) = chiA H a := by
  apply WithZero.coe_injective
  simp only [chi, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map, Units.val_mk0]
  change (IsLocalization.toLocalizationMap (nonZeroDivisors A) K).lift _
    ((IsLocalization.toLocalizationMap (nonZeroDivisors A) K) a) = _
  rw [Submonoid.LocalizationMap.lift_eq]
  simp [chiZ, ha]

/-- The character kills squares. -/
theorem chi_sq (x : Kˣ) : chi H K (x^2) = 1 := by
  rw [map_pow, sq_eq_one]

/-- **Square criterion.** If the character vanishes, then `x c² = b^(2m) y` for some nonzero
`c ∈ A` and a unit `y` that is a square modulo every power of `b`. -/
theorem chi_eq_one_sq (x : Kˣ) (h : chi H K x = 1) (N : ℕ) :
    ∃ (c y ρ : A) (m : ℕ), c ≠ 0 ∧ ¬ b ∣ y ∧
      (x : K) * (algebraMap A K c)^2 = algebraMap A K (b^(2*m) * y) ∧ b^N ∣ y - ρ^2 := by
  obtain ⟨⟨a0, c, hc⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors A) (x : K)
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hinj := IsFractionRing.injective A K
  have hcK : algebraMap A K c ≠ 0 := fun h0 ↦ hc0 (hinj (h0.trans (map_zero _).symm))
  have ha0 : a0 ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hx
    exact x.ne_zero (by simp [hcK] at hx)
  have hx' : (x : K) * algebraMap A K c = algebraMap A K a0 := hx
  have haK : algebraMap A K (a0 * c) ≠ 0 :=
    fun h0 ↦ mul_ne_zero ha0 hc0 (hinj (h0.trans (map_zero _).symm))
  have hu : Units.mk0 (algebraMap A K (a0 * c)) haK = x * (Units.mk0 _ hcK)^2 := by
    ext
    simp [← hx', sq]
    ring
  have hchi : chiA H (a0 * c) = 1 := by
    rw [← chi_algebraMap H (mul_ne_zero ha0 hc0) haK, hu, map_mul, h, chi_sq, one_mul]
  obtain ⟨n, e, f, hcoord⟩ := coord_exists H (mul_ne_zero ha0 hc0)
  rw [chiA_spec H (mul_ne_zero ha0 hc0) hcoord] at hchi
  obtain ⟨hn, rfl, rfl⟩ := pack_eq_zero (Multiplicative.ofAdd.injective hchi)
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff_even.mp hn)
  obtain ⟨y, hay, hy, hyu⟩ := hcoord
  obtain ⟨ρ, hρ⟩ := sq_mod_pow H hyu N
  refine ⟨c, y, ρ, m, hc0, hy, ?_, hρ⟩
  rw [← hm.trans (two_mul m).symm, ← hay, map_mul, ← hx']
  ring

end Ring

/-! ## Verified list arithmetic in `ℤ[t][b]`

An element is a list (indexed by powers of `b`) of lists (indexed by powers of `t`) of
integers. The functions below reduce by `T(t) = 0`, `b⁵ = r(t)` and modulo `m`; each step is
proved to preserve the value in any ring where these relations hold. -/

namespace Cert

def add1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, c :: cs => (a + c) :: add1 as cs

def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => add1 (q.map (a * ·)) (0 :: mul1 as q)

/-- Multiplication by `t` of a reduced list, using `t⁵ = -t⁴ + 4t³ + 3t² - 3t - 1`. -/
def timesT : List ℤ → List ℤ
  | [q0, q1, q2, q3, q4] => [-q4, q0 - 3*q4, q1 + 3*q4, q2 + 4*q4, q3 - q4]
  | q => 0 :: q

def redT : List ℤ → List ℤ
  | [] => []
  | c :: cs => add1 [c] (timesT (redT cs))

def modL (m : ℤ) (p : List ℤ) : List ℤ := p.map (· % m)

def nfT (m : ℤ) (p : List ℤ) : List ℤ := modL m (redT p)

def addB : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, c :: cs => add1 a c :: addB as cs

def mulB : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: as, q => addB (q.map (mul1 a)) ([] :: mulB as q)

/-- The radicand `r(t) = -2t⁴ + 6t² - 2`. -/
def rad : List ℤ := [-2, 0, 6, 0, -2]

def timesB (m : ℤ) : List (List ℤ) → List (List ℤ)
  | [q0, q1, q2, q3, q4] => [nfT m (mul1 q4 rad), q0, q1, q2, q3]
  | q => [] :: q

def redB (m : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | c :: cs => addB [nfT m c] (timesB m (redB m cs))

def nf (m : ℤ) (p : List (List ℤ)) : List (List ℤ) := (redB m p).map (nfT m)

def mul (m : ℤ) (p q : List (List ℤ)) : List (List ℤ) := nf m (mulB p q)

def bpow (m : ℤ) : ℕ → List (List ℤ)
  | 0 => [[1]]
  | n + 1 => mul m [[], [1]] (bpow m n)

def negB (p : List (List ℤ)) : List (List ℤ) := p.map (·.map (- ·))

/-- The generator `1 + b^(2l+1) t^k`. -/
def genL (l k : ℕ) : List (List ℤ) :=
  addB [[1]] (List.replicate (2*l+1) [] ++ [List.replicate k 0 ++ [1]])

/-- The product of generators selected by the bits of `E` (bit `5l + k`, and bit 25 for `5`). -/
def genProd (m : ℤ) (E : ℕ) : List (List ℤ) :=
  (List.finRange 5).foldr (fun l acc ↦ (List.finRange 5).foldr (fun k acc' ↦
      if E.testBit (5*l.val+k.val) then mul m (genL l.val k.val) acc' else acc') acc)
    (if E.testBit 25 then [[5]] else [[1]])

def kexp (N j : ℕ) : ℕ := (N - j + 4) / 5

/-- Every coefficient of `b^j` (for `j ≥ j₀`) is divisible by `2^⌈(N-j)/5⌉`. -/
def divOK (N : ℕ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | j, c :: cs => c.all (fun z ↦ z % (2^kexp N j : ℤ) == 0) && divOK N (j+1) cs

def eBits (E : ℕ) : Fin 5 → Fin 5 → ZMod 2 := fun l k ↦ if E.testBit (5*l.val+k.val) then 1 else 0

def fBit (E : ℕ) : ZMod 2 := if E.testBit 25 then 1 else 0

/-- The certificate check: `a·G(E)·σ² ≡ bⁿ (mod bⁿ⁺¹¹)` and `στ ≡ 1 (mod b)`, computed
modulo `2¹¹`. -/
def checkCert (a : List (List ℤ)) (n E : ℕ) (σ τ : List (List ℤ)) : Bool :=
  let m : ℤ := 2^11
  decide (n + 11 ≤ 55) &&
  divOK (n+11) 0 (nf m (addB (mul m (mul m (nf m a) (genProd m E)) (mul m σ σ)) (negB (bpow m n)))) &&
  divOK 1 0 (nf m (addB (mul m σ τ) [[-1]]))

section Eval

variable {S : Type*} [CommRing S] (t b : S)

def evT : List ℤ → S
  | [] => 0
  | a :: as => (a : S) + t * evT as

def evB : List (List ℤ) → S
  | [] => 0
  | p :: ps => evT t p + b * evB ps

theorem evT_add1 (p q : List ℤ) : evT t (add1 p q) = evT t p + evT t q := by
  induction p generalizing q with
  | nil => simp [add1, evT]
  | cons a as ih =>
    cases q with
    | nil => simp [add1, evT]
    | cons c cs => simp only [add1, evT, ih, Int.cast_add]; ring

theorem evT_map_mul (a : ℤ) (q : List ℤ) : evT t (q.map (a * ·)) = a * evT t q := by
  induction q with
  | nil => simp [evT]
  | cons c cs ih => simp only [List.map_cons, evT, ih, Int.cast_mul]; ring

theorem evT_mul1 (p q : List ℤ) : evT t (mul1 p q) = evT t p * evT t q := by
  induction p with
  | nil => simp [mul1, evT]
  | cons a as ih => simp only [mul1, evT_add1, evT_map_mul, evT, ih, Int.cast_zero]; ring

theorem evT_timesT (hT : elevenTracePolynomial t = 0) (q : List ℤ) :
    evT t (timesT q) = t * evT t q := by
  unfold timesT
  split
  · unfold elevenTracePolynomial at hT
    simp only [evT, Int.cast_neg, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rename_i q4
    linear_combination (-(q4 : S)) * hT
  · simp [evT]

theorem evT_redT (hT : elevenTracePolynomial t = 0) (p : List ℤ) : evT t (redT p) = evT t p := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp only [redT, evT_add1, evT_timesT t hT, ih, evT]; ring

theorem intCast_emod {m : ℤ} (hm : (m : S) = 0) (z : ℤ) : ((z % m : ℤ) : S) = z := by
  conv_rhs => rw [← Int.emod_add_mul_ediv z m]
  push_cast
  rw [hm, zero_mul, add_zero]

theorem evT_modL {m : ℤ} (hm : (m : S) = 0) (p : List ℤ) : evT t (modL m p) = evT t p := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp only [modL, List.map_cons, evT] at ih ⊢; rw [ih, intCast_emod hm]

theorem evT_nfT (hT : elevenTracePolynomial t = 0) {m : ℤ} (hm : (m : S) = 0) (p : List ℤ) :
    evT t (nfT m p) = evT t p := by
  rw [nfT, evT_modL t hm, evT_redT t hT]

theorem evB_addB (p q : List (List ℤ)) : evB t b (addB p q) = evB t b p + evB t b q := by
  induction p generalizing q with
  | nil => simp [addB, evB]
  | cons a as ih =>
    cases q with
    | nil => simp [addB, evB]
    | cons c cs => simp only [addB, evB, ih, evT_add1]; ring

theorem evB_map_mul1 (a : List ℤ) (q : List (List ℤ)) :
    evB t b (q.map (mul1 a)) = evT t a * evB t b q := by
  induction q with
  | nil => simp [evB]
  | cons c cs ih => simp only [List.map_cons, evB, ih, evT_mul1]; ring

theorem evB_mulB (p q : List (List ℤ)) : evB t b (mulB p q) = evB t b p * evB t b q := by
  induction p with
  | nil => simp [mulB, evB]
  | cons a as ih => simp only [mulB, evB_addB, evB_map_mul1, evB, ih, evT]; ring

variable {t b}
variable (hT : elevenTracePolynomial t = 0) (hb : b^5 = evT t rad) {m : ℤ} (hm : (m : S) = 0)
include hT hb hm

theorem evB_timesB (q : List (List ℤ)) : evB t b (timesB m q) = b * evB t b q := by
  unfold timesB
  split
  · rename_i q0 q1 q2 q3 q4
    simp only [evB, evT_nfT t hT hm, evT_mul1]
    rw [← hb]
    ring
  · simp [evB, evT]

theorem evB_redB (p : List (List ℤ)) : evB t b (redB m p) = evB t b p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [redB, evB_addB, evB_timesB hT hb hm, ih, evB, evT_nfT t hT hm]
    ring

omit hb in
theorem evB_map_nfT (p : List (List ℤ)) : evB t b (p.map (nfT m)) = evB t b p := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, evB, ih, evT_nfT t hT hm]

theorem evB_nf (p : List (List ℤ)) : evB t b (nf m p) = evB t b p := by
  rw [nf, evB_map_nfT hT hm, evB_redB hT hb hm]

theorem evB_mul (p q : List (List ℤ)) : evB t b (mul m p q) = evB t b p * evB t b q := by
  rw [mul, evB_nf hT hb hm, evB_mulB]

theorem evB_bpow (n : ℕ) : evB t b (bpow m n) = b^n := by
  induction n with
  | zero => simp [bpow, evB, evT]
  | succ n ih => rw [bpow, evB_mul hT hb hm, ih]; simp [evB, evT]; ring

omit hT hb hm in
theorem evB_negB (p : List (List ℤ)) : evB t b (negB p) = - evB t b p := by
  have hT' : ∀ c : List ℤ, evT t (c.map (- ·)) = - evT t c := by
    intro c
    induction c with
    | nil => simp [evT]
    | cons a as ih => simp only [List.map_cons, evT, ih, Int.cast_neg]; ring
  induction p with
  | nil => simp [negB, evB]
  | cons c cs ih => simp only [negB, List.map_cons, evB] at ih ⊢; rw [ih, hT']; ring

omit hT hb hm in
theorem evB_genL (l k : ℕ) : evB t b (genL l k) = 1 + b^(2*l+1) * t^k := by
  have h1 : ∀ n (r : List (List ℤ)), evB t b (List.replicate n [] ++ r) = b^n * evB t b r := by
    intro n r
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, evB, evT, ih]; ring
  have h2 : ∀ k, evT t (List.replicate k 0 ++ [1]) = t^k := by
    intro k
    induction k with
    | zero => simp [evT]
    | succ k ih => simp [List.replicate_succ, evT, ih]; ring
  rw [genL, evB_addB, h1]
  simp [evB, evT, h2]

omit hb hT hm in
theorem evB_foldr {ι : Type*} (L : List ι) (F : ι → List (List ℤ) → List (List ℤ))
    (c : ι → S) (hF : ∀ i acc, evB t b (F i acc) = c i * evB t b acc) (init : List (List ℤ)) :
    evB t b (L.foldr F init) = (L.map c).prod * evB t b init := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.foldr_cons, hF, ih, List.map_cons, List.prod_cons]; ring

omit hT hb hm in
theorem pow_eBits (x : S) (E : ℕ) (l k : Fin 5) :
    x^(eBits E l k).val = if E.testBit (5*l.val+k.val) then x else 1 := by
  unfold eBits
  split_ifs <;> simp

theorem evB_genProd (E : ℕ) : evB t b (genProd m E) = G b t (eBits E) (fBit E) := by
  unfold genProd G
  rw [evB_foldr (L := List.finRange 5) (c := fun l ↦ ∏ k, gen b t l k ^ (eBits E l k).val)]
  · rw [← Fin.prod_univ_def]
    congr 1
    unfold fBit
    split_ifs <;> simp [evB, evT]
  · intro l acc
    rw [evB_foldr (L := List.finRange 5) (c := fun k ↦ gen b t l k ^ (eBits E l k).val),
      ← Fin.prod_univ_def]
    intro k acc'
    rw [pow_eBits]
    split_ifs
    · rw [evB_mul hT hb hm, evB_genL, gen]
    · rw [one_mul]

end Eval

theorem evT_div {R : Type*} [CommRing R] (t : R) (d : ℤ) (c : List ℤ) (h : ∀ z ∈ c, d ∣ z) :
    evT t c = (d : R) * evT t (c.map (· / d)) := by
  induction c with
  | nil => simp [evT]
  | cons a as ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, evT, ih h.2]
    conv_lhs => rw [← Int.mul_ediv_cancel' h.1]
    push_cast
    ring

theorem evB_coeffs_gen {R : Type*} [CommRing R] (t b : R) (cs : List ℤ) :
    evB t b (cs.map fun c ↦ [c]) = Polynomial.aeval b (ElevenCharacterTable.polynomialFromCoefficients cs) := by
  induction cs with
  | nil => simp [evB, ElevenCharacterTable.polynomialFromCoefficients]
  | cons a cs ih => simp [evB, evT, ElevenCharacterTable.polynomialFromCoefficients, ih]

theorem divOK_sound {R : Type*} [CommRing R] {t b ε : R} (h2 : (2 : R) = b^5 * ε) (N : ℕ) :
    ∀ (j : ℕ) (X : List (List ℤ)), divOK N j X = true → b^N ∣ b^j * evB t b X := by
  intro j X
  induction X generalizing j with
  | nil => intro _; simp [evB]
  | cons c cs ih =>
    intro h
    simp only [divOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    rw [evB, mul_add]
    refine dvd_add ?_ (by rw [← mul_assoc, ← pow_succ]; exact ih (j+1) h.2)
    rw [evT_div t (2^kexp N j) c fun z hz ↦ Int.dvd_of_emod_eq_zero (h.1 z hz)]
    push_cast
    rw [h2, mul_pow, ← pow_mul]
    have : b^j * ((b^(5 * kexp N j)) * ε^kexp N j * evT t (c.map (· / 2^kexp N j))) =
        b^(j + 5 * kexp N j) * (ε^kexp N j * evT t (c.map (· / 2^kexp N j))) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow b (by unfold kexp; omega)) _

/-- **Soundness of the certificate check** in any domain-free setting with `2 = b⁵ε`. -/
theorem checkCert_sound {R : Type*} [CommRing R] {t b ε : R} (h2 : (2 : R) = b^5 * ε)
    (hT : elevenTracePolynomial t = 0) (hb : b^5 = evT t rad)
    {a : List (List ℤ)} {n E : ℕ} {σ τ : List (List ℤ)} (h : checkCert a n E σ τ = true) :
    b^(n+11) ∣ evB t b a * G b t (eBits E) (fBit E) * (evB t b σ)^2 - b^n ∧
      b ∣ evB t b σ * evB t b τ - 1 := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, h1⟩, h3⟩ := h
  have hMR : (((2 : ℤ)^11 : ℤ) : R) = 2^11 := by push_cast; ring
  generalize hM : (2 : ℤ)^11 = M at h1 h3 hMR
  let I : Ideal R := span {(M : R)}
  let π := Ideal.Quotient.mk I
  have hm : ((M : ℤ) : R ⧸ I) = 0 := by
    rw [← map_intCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hT' : elevenTracePolynomial (π t) = 0 := by
    simpa [elevenTracePolynomial, map_ofNat] using congrArg π hT
  have evMap : ∀ p : List ℤ, evT (π t) p = π (evT t p) := by
    intro p
    induction p with
    | nil => simp [evT]
    | cons a as ih => simp [evT, ih]
  have evMapB : ∀ p : List (List ℤ), evB (π t) (π b) p = π (evB t b p) := by
    intro p
    induction p with
    | nil => simp [evB]
    | cons a as ih => simp [evB, ih, evMap]
  have hb' : (π b)^5 = evT (π t) rad := by rw [evMap, ← hb, map_pow]
  have hGm : π (G b t (eBits E) (fBit E)) = G (π b) (π t) (eBits E) (fBit E) := by
    simp [G, gen, map_prod, map_ofNat]
  have h2b : ∀ K : ℕ, K ≤ 55 → ∀ x : R, (M : R) ∣ x → b^K ∣ x := by
    intro K hK x hx
    refine dvd_trans (pow_dvd_pow b hK) (dvd_trans ⟨ε^11, ?_⟩ hx)
    rw [hMR, h2]
    ring
  have key : ∀ X : List (List ℤ), ∀ Y : R, evB (π t) (π b) (nf M X) = π Y →
      (M : R) ∣ Y - evB t b (nf M X) := by
    intro X Y hX
    rw [evMapB] at hX
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hX.symm)
  constructor
  · have hX : evB (π t) (π b) (nf M (addB (mul M (mul M (nf M a) (genProd M E)) (mul M σ σ))
        (negB (bpow M n)))) =
        π (evB t b a * G b t (eBits E) (fBit E) * (evB t b σ)^2 - b^n) := by
      simp only [evB_nf hT' hb' hm, evB_addB, evB_mul hT' hb' hm, evB_genProd hT' hb' hm,
        evB_negB, evB_bpow hT' hb' hm]
      simp only [evMapB, map_sub, map_mul, map_pow, hGm]
      ring
    have := dvd_add (h2b (n+11) hn _ (key _ _ hX))
      (by simpa using divOK_sound (t := t) h2 (n+11) 0 _ h1)
    simpa using this
  · have hX : evB (π t) (π b) (nf M (addB (mul M σ τ) [[-1]])) =
        π (evB t b σ * evB t b τ - 1) := by
      simp only [evB_nf hT' hb' hm, evB_addB, evB_mul hT' hb' hm]
      simp only [evMapB, map_sub, map_mul]
      simp [evB, evT]
      ring
    have := dvd_add (h2b 1 (by norm_num) _ (key _ _ hX))
      (by simpa using divOK_sound (t := t) h2 1 0 _ h3)
    simpa using this

end Cert

/-! ## The degree-25 field -/

section Concrete

open NumberField ElevenCharacterTable ElevenDyadicMatrix Cert Matrix Polynomial

local notation "OL" => 𝓞 ElevenSelmerField
local notation "OK" => 𝓞 ElevenRealField

/-- The uniformizer `b` of the dyadic prime. -/
noncomputable abbrev bL : OL := elevenSelmerIntegral

/-- The image of `t = ζ + ζ⁻¹`. -/
noncomputable abbrev tL : OL := algebraMap OK OL elevenRealTrace

/-- The unit `e` with `r(t) = 2e`. -/
noncomputable def unitE : OK := -elevenRealTrace^4 + 3*elevenRealTrace^2 - 1

/-- The unit `ε = (2+t)e = e⁻¹`, so that `2 = b⁵ε`. -/
noncomputable abbrev epsL : OL := algebraMap OK OL ((2 + elevenRealTrace) * unitE)

theorem unitE_sq : (2 + elevenRealTrace) * unitE^2 = 1 := by
  have h := elevenRadicand_square elevenRealTrace_eq_zero
  simp only [elevenRadicand] at h
  apply mul_left_cancel₀ (show (4 : OK) ≠ 0 by norm_num)
  unfold unitE
  linear_combination h

theorem bL_pow_five : bL^5 = algebraMap OK OL (2 * unitE) := by
  rw [bL, elevenSelmerIntegral_pow]
  congr 1
  simp only [elevenRadicand, unitE]
  ring

theorem bL_hyp : Hyp bL tL epsL where
  prime := by
    have hb0 : bL ≠ 0 := fun h ↦ elevenSelmerGenerator_ne_zero (congrArg Subtype.val h)
    exact (Ideal.span_singleton_prime hb0).mp elevenDyadicPrime_isMaximal.isPrime
  maximal := elevenDyadicPrime_isMaximal
  two_eq := by
    rw [bL_pow_five, epsL, ← map_mul, show 2 * unitE * ((2 + elevenRealTrace) * unitE) = 2 by
      linear_combination 2 * unitE_sq, map_ofNat]
  eps := by
    intro h
    have hu : IsUnit epsL := IsUnit.of_mul_eq_one (algebraMap OK OL unitE) (by
      rw [epsL, ← map_mul, show (2 + elevenRealTrace) * unitE * unitE = 1 by
        linear_combination unitE_sq, map_one])
    have hb0 : bL ≠ 0 := fun h ↦ elevenSelmerGenerator_ne_zero (congrArg Subtype.val h)
    exact ((Ideal.span_singleton_prime hb0).mp elevenDyadicPrime_isMaximal.isPrime).not_isUnit
      (isUnit_of_dvd_unit h hu)
  trace := by
    simpa [elevenTracePolynomial, map_ofNat] using congrArg (algebraMap OK OL) elevenRealTrace_eq_zero
  card := elevenDyadicPrime_residue_card

theorem bL_pow_five_rad : bL^5 = evT tL rad := by
  rw [bL_pow_five]
  simp only [evT, rad, unitE, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
  ring

/-- **The dyadic character** of `L`, in the filtration coordinates. -/
noncomputable def dyadicChi : ElevenSelmerFieldˣ →* Multiplicative (Fin 27 → ZMod 2) :=
  chi bL_hyp ElevenSelmerField

/-- Certificates `(n, E, σ, τ)` for the 22 representatives, generated by `b54/cert2.gp`. -/
def repCerts : Vector (ℕ × ℕ × List (List ℤ) × List (List ℤ)) 22 := #v[
  (0, 0b00000000000111010000000000, [[5, 10, 2032, 2042, 6], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[1149, 1848, 1812, 1788, 448], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]),
  (40, 0b00000000000111000000000000, [[4, 12, 2039, 2039, 2], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[1723, 997, 249, 1061, 1295], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]),
  (40, 0b10000000000101010000000000, [[1997, 1925, 242, 80, 1935], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[1784, 385, 1780, 1975, 543], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]),
  (40, 0b10000000000001010000000000, [[0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[1434, 703, 131, 621, 1025], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]),
  (30, 0b00000000000010100000000000, [[1, 1, 1, 1, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[1724, 1510, 1099, 1035, 962], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]),
  (40, 0b00000000000101110000000001, [[102, 256, 1617, 1856, 200], [102, 256, 1617, 1856, 200], [102, 256, 1617, 1856, 200], [2028, 2000, 91, 30, 2008], [2028, 2000, 91, 30, 2008]], [[1376, 1887, 87, 1390, 131], [240, 938, 738, 1268, 1170], [984, 7, 711, 118, 691], [308, 1684, 1808, 1976, 1972], [984, 112, 1768, 768, 1968]]),
  (40, 0b10000011111000000001000011, [[1914, 532, 725, 1735, 1457], [1978, 682, 424, 1644, 1598], [95, 671, 845, 1301, 858], [495, 1253, 8, 1123, 850], [1917, 1377, 150, 949, 1788]], [[1733, 830, 850, 1131, 1145], [1616, 954, 386, 1010, 134], [1690, 1732, 918, 440, 960], [1916, 494, 1494, 1020, 1990], [1382, 1087, 634, 2039, 1834]]),
  (40, 0b01010100011101010100101011, [[484, 245, 20, 346, 1117], [328, 734, 1143, 1467, 668], [249, 482, 196, 1004, 1297], [1627, 737, 730, 438, 1252], [1520, 507, 629, 231, 1185]], [[1545, 1133, 1078, 254, 1522], [486, 416, 284, 530, 336], [1615, 1922, 1012, 527, 1855], [2036, 1872, 736, 606, 1038], [1473, 1480, 690, 663, 162]]),
  (40, 0b00001000000111011111001100, [[215, 1397, 616, 337, 123], [56, 354, 2030, 46, 451], [1628, 767, 887, 1896, 1208], [1957, 1641, 351, 1607, 828], [1817, 599, 806, 995, 3]], [[58, 245, 1216, 696, 700], [1192, 426, 1774, 140, 428], [1489, 1740, 0, 671, 1842], [608, 1556, 2030, 1382, 876], [778, 2021, 333, 321, 35]]),
  (40, 0b01000111011111110001000011, [[1917, 159, 1084, 463, 963], [1504, 862, 289, 697, 791], [805, 906, 890, 1595, 1696], [44, 1338, 1586, 1455, 1537], [1424, 53, 1854, 506, 1282]], [[1502, 109, 736, 1760, 500], [1196, 742, 1132, 1648, 938], [1916, 524, 1282, 1627, 837], [590, 844, 934, 1712, 1464], [1282, 1493, 493, 1695, 252]]),
  (40, 0b00011110101110110010101001, [[806, 113, 1077, 1197, 503], [1060, 1495, 148, 421, 307], [486, 941, 1928, 1133, 287], [1459, 123, 1448, 505, 1323], [1888, 1342, 89, 1417, 1641]], [[292, 1272, 1564, 908, 93], [306, 1068, 434, 730, 32], [1311, 1006, 345, 997, 746], [1784, 1726, 1410, 1116, 1136], [1914, 1027, 1549, 1738, 797]]),
  (40, 0b11110010000100001100100110, [[1497, 409, 1908, 510, 1543], [1867, 1551, 716, 1673, 208], [802, 954, 318, 646, 1447], [903, 160, 1397, 488, 134], [1415, 1855, 1189, 1142, 1461]], [[780, 1901, 800, 1499, 855], [1462, 1326, 1060, 1256, 1374], [1053, 780, 749, 1743, 1492], [1682, 1786, 1414, 1234, 1162], [914, 50, 1547, 1359, 1683]]),
  (40, 0b01001010100101011110010000, [[389, 1872, 519, 1287, 1418], [720, 456, 1625, 1963, 73], [1240, 781, 1890, 1470, 818], [588, 702, 815, 2046, 571], [2, 30, 90, 1987, 1962]], [[1625, 1820, 1026, 1552, 397], [1088, 302, 1174, 506, 1930], [575, 181, 104, 577, 913], [590, 806, 1576, 538, 840], [1536, 347, 451, 1478, 266]]),
  (40, 0b00101011001001100001010111, [[666, 232, 1235, 596, 127], [1177, 108, 397, 905, 647], [1060, 295, 1644, 1089, 423], [1941, 1987, 1825, 1518, 1017], [1831, 1028, 1205, 114, 1545]], [[86, 1434, 1202, 1517, 133], [1802, 756, 1462, 846, 704], [1887, 531, 1345, 328, 807], [718, 436, 1472, 276, 480], [483, 159, 1963, 988, 1163]]),
  (40, 0b10110100000010100111111100, [[698, 1839, 1105, 606, 919], [1894, 195, 615, 792, 2044], [186, 1513, 427, 1612, 337], [1894, 42, 36, 492, 198], [715, 1473, 746, 1448, 801]], [[1848, 28, 953, 456, 1272], [1224, 1786, 1068, 1192, 1842], [655, 1538, 227, 1706, 51], [1974, 24, 280, 54, 276], [1817, 833, 1761, 1239, 354]]),
  (1, 0b00000000000111010000000000, [[5, 10, 2032, 2042, 6], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[1149, 1848, 1812, 1788, 448], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]),
  (40, 0b00011100011100100001100001, [[1830, 918, 185, 698, 1890], [1830, 918, 185, 698, 1890], [231, 577, 1075, 1643, 411], [1842, 1561, 956, 304, 1591], [1611, 984, 1929, 709, 1180]], [[1804, 1811, 1311, 74, 1183], [1650, 1784, 352, 1032, 1632], [394, 1893, 1469, 1636, 515], [898, 232, 1242, 556, 730], [349, 1559, 625, 976, 1332]]),
  (40, 0b00011111100000000001011101, [[350, 841, 126, 901, 421], [1778, 903, 1901, 919, 169], [1967, 569, 2025, 959, 922], [1007, 1186, 1766, 1468, 1345], [1299, 1700, 827, 869, 518]], [[509, 755, 1408, 1876, 485], [1232, 1184, 180, 422, 306], [39, 676, 1002, 746, 1860], [1854, 1068, 1500, 290, 820], [1376, 338, 809, 471, 1676]]),
  (0, 0b11100011101000000000000001, [[1395, 1378, 1170, 454, 156], [2023, 1982, 98, 70, 2024], [1309, 170, 986, 1438, 794], [1247, 21, 1286, 1523, 640], [1243, 19, 1328, 1514, 609]], [[1029, 1216, 1912, 8, 96], [468, 432, 404, 1012, 336], [225, 520, 676, 368, 580], [964, 800, 408, 896, 860], [788, 1476, 1288, 1338, 1430]]),
  (40, 0b00001101111100100000011111, [[793, 1756, 874, 411, 2], [1481, 1440, 2012, 1784, 1210], [160, 934, 1285, 1905, 781], [555, 917, 1261, 1513, 1141], [1414, 924, 863, 1807, 564]], [[244, 1037, 1767, 1630, 1584], [1706, 1420, 1148, 96, 306], [672, 85, 953, 1848, 1613], [838, 2014, 1232, 566, 1516], [564, 310, 1064, 1259, 244]]),
  (40, 0b10011011000110111010000101, [[1093, 500, 1870, 1412, 1339], [145, 1474, 118, 1779, 637], [1994, 1989, 1465, 10, 963], [212, 854, 1589, 442, 1034], [1428, 279, 1154, 1220, 100]], [[1919, 1256, 1421, 1933, 742], [1558, 126, 1564, 858, 748], [202, 301, 716, 136, 40], [214, 886, 1824, 238, 770], [250, 1574, 1696, 1850, 1822]]),
  (30, 0b00111001110100110100101000, [[880, 1262, 1997, 412, 1808], [6, 1804, 797, 730, 1643], [1598, 727, 484, 1556, 1635], [834, 1699, 1627, 481, 1144], [1459, 944, 784, 1675, 797]], [[340, 1135, 1975, 978, 1731], [1316, 1682, 1858, 600, 1622], [842, 1559, 776, 196, 1245], [166, 544, 448, 1278, 942], [873, 534, 183, 232, 359]])]

/-- Disk representatives modulo 2¹¹ with certificates `(a, E, σ, τ)`. -/
def diskCerts : Vector (List (List ℤ) × ℕ × List (List ℤ) × List (List ℤ)) 2 := #v[
  ([[1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [866, 1422, 1288, 336, 1904], [0, 0, 0, 0, 0], [1181, 626, 760, 1712, 144]], 0b00110101101000000000000000, [[1, 0, 0, 0, 0], [2046, 0, 6, 0, 2046], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]], [[1329, 1024, 1072, 1584, 1600], [24, 1584, 480, 1248, 1320], [582, 1960, 1584, 216, 1640], [860, 32, 796, 832, 1340], [721, 832, 320, 1152, 704]]),
  ([[1, 0, 0, 0, 0], [868, 624, 1476, 2004, 644], [936, 1458, 720, 736, 520], [1198, 1832, 30, 608, 802], [1658, 914, 442, 1216, 1688]], 0b01011101101000000000000000, [[1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]], [[769, 736, 1632, 1600, 1632], [1224, 144, 1760, 416, 1272], [1328, 1968, 1824, 976, 240], [1946, 1792, 562, 0, 1946], [1950, 2000, 1808, 736, 1040]])]

def changeRows : Vector ℕ 27 := #v[0b000000000000000000000000001, 0b011001000100000011000000100, 0b000000000000000000000001000, 0b011101110100000001010010000, 0b000001111110000010110000010, 0b011001000100000011000100000, 0b000001111110000010000100000, 0b000000000000000001010100000, 0b011101110100000001001000000, 0b000001111110000010000000000, 0b011101110100000010001000000, 0b011101110101011101010100001, 0b000000000001100010000000000, 0b000000000000011100000100001, 0b011101110100111011010100000, 0b000000000000101110000100001, 0b011101111100000011010000010, 0b011001011100000001000000010, 0b011101001110000011010100000, 0b011101000010000011010100010, 0b000000100100000010000000010, 0b000011000100000001011100000, 0b001011110000000001001000010, 0b000101000000000001001100010, 0b001111110000000010010000010, 0b010000110100000000010000000, 0b100100110001101110010000011]

def changeInvRows : Vector ℕ 27 := #v[0b000000000000000000000000001, 0b001010111100000001111000000, 0b000000000000000001001100010, 0b000000000000000000000000100, 0b011001110100000011010101000, 0b000000000000000001001000000, 0b011101011010000011001100000, 0b000100101110000000111000000, 0b001110010010000000000010000, 0b000100101110000001100000000, 0b000100101110000011000000000, 0b000000000000101100000000001, 0b011001110101110010011100000, 0b011001110101001111010100000, 0b011101011010011100010100000, 0b011001110100010111010100000, 0b000000110110000000000100000, 0b011101000000000000010100000, 0b010111100100000001101100000, 0b011001110010000010011000000, 0b010011110010000010101100000, 0b000100111100000011001000000, 0b000101100110000000000000000, 0b010011110100000001010100000, 0b011010010010000000101000000, 0b000011101110000000011000000, 0b101110010011010110111100000]

/-- The fixed invertible change of coordinates to the B11/B38 coordinates. -/
def changeMatrix : Matrix (Fin 27) (Fin 27) (ZMod 2) := fun i ↦ bits changeRows[i]

def changeInverse : Matrix (Fin 27) (Fin 27) (ZMod 2) := fun i ↦ bits changeInvRows[i]

set_option maxRecDepth 10000 in
private theorem changeInverse_entries : ∀ i j, (∑ k, changeInverse i k * changeMatrix k j) =
    (if i = j then 1 else 0) := by decide +kernel

theorem changeInverse_mul : changeInverse * changeMatrix = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.one_apply] using changeInverse_entries i j

theorem changeMatrix_injective {v : Fin 27 → ZMod 2} (h : changeMatrix *ᵥ v = 0) : v = 0 := by
  have := congrArg (changeInverse *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec, changeInverse_mul, Matrix.one_mulVec, Matrix.mulVec_zero]
    using this

/-- The change of coordinates as a hom of multiplicative groups. -/
def changeHom : Multiplicative (Fin 27 → ZMod 2) →* Multiplicative (Fin 27 → ZMod 2) :=
  AddMonoidHom.toMultiplicative (Matrix.mulVecLin changeMatrix).toAddMonoidHom

theorem changeHom_toAdd (m : Multiplicative (Fin 27 → ZMod 2)) :
    (changeHom m).toAdd = changeMatrix *ᵥ m.toAdd := rfl

/-- **The dyadic character in the coordinates of `ElevenDyadicMatrix`.** -/
noncomputable def dyadicCharacter : ElevenSelmerFieldˣ →* Multiplicative (Fin 27 → ZMod 2) :=
  changeHom.comp dyadicChi

set_option maxRecDepth 100000

theorem repCert_ok_0 : checkCert (characterCoefficients[0].map fun c ↦ [c])
    repCerts[0].1 repCerts[0].2.1 repCerts[0].2.2.1 repCerts[0].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_1 : checkCert (characterCoefficients[1].map fun c ↦ [c])
    repCerts[1].1 repCerts[1].2.1 repCerts[1].2.2.1 repCerts[1].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_2 : checkCert (characterCoefficients[2].map fun c ↦ [c])
    repCerts[2].1 repCerts[2].2.1 repCerts[2].2.2.1 repCerts[2].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_3 : checkCert (characterCoefficients[3].map fun c ↦ [c])
    repCerts[3].1 repCerts[3].2.1 repCerts[3].2.2.1 repCerts[3].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_4 : checkCert (characterCoefficients[4].map fun c ↦ [c])
    repCerts[4].1 repCerts[4].2.1 repCerts[4].2.2.1 repCerts[4].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_5 : checkCert (characterCoefficients[5].map fun c ↦ [c])
    repCerts[5].1 repCerts[5].2.1 repCerts[5].2.2.1 repCerts[5].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_6 : checkCert (characterCoefficients[6].map fun c ↦ [c])
    repCerts[6].1 repCerts[6].2.1 repCerts[6].2.2.1 repCerts[6].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_7 : checkCert (characterCoefficients[7].map fun c ↦ [c])
    repCerts[7].1 repCerts[7].2.1 repCerts[7].2.2.1 repCerts[7].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_8 : checkCert (characterCoefficients[8].map fun c ↦ [c])
    repCerts[8].1 repCerts[8].2.1 repCerts[8].2.2.1 repCerts[8].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_9 : checkCert (characterCoefficients[9].map fun c ↦ [c])
    repCerts[9].1 repCerts[9].2.1 repCerts[9].2.2.1 repCerts[9].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_10 : checkCert (characterCoefficients[10].map fun c ↦ [c])
    repCerts[10].1 repCerts[10].2.1 repCerts[10].2.2.1 repCerts[10].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_11 : checkCert (characterCoefficients[11].map fun c ↦ [c])
    repCerts[11].1 repCerts[11].2.1 repCerts[11].2.2.1 repCerts[11].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_12 : checkCert (characterCoefficients[12].map fun c ↦ [c])
    repCerts[12].1 repCerts[12].2.1 repCerts[12].2.2.1 repCerts[12].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_13 : checkCert (characterCoefficients[13].map fun c ↦ [c])
    repCerts[13].1 repCerts[13].2.1 repCerts[13].2.2.1 repCerts[13].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_14 : checkCert (characterCoefficients[14].map fun c ↦ [c])
    repCerts[14].1 repCerts[14].2.1 repCerts[14].2.2.1 repCerts[14].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_15 : checkCert (characterCoefficients[15].map fun c ↦ [c])
    repCerts[15].1 repCerts[15].2.1 repCerts[15].2.2.1 repCerts[15].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_16 : checkCert (characterCoefficients[16].map fun c ↦ [c])
    repCerts[16].1 repCerts[16].2.1 repCerts[16].2.2.1 repCerts[16].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_17 : checkCert (characterCoefficients[17].map fun c ↦ [c])
    repCerts[17].1 repCerts[17].2.1 repCerts[17].2.2.1 repCerts[17].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_18 : checkCert (characterCoefficients[18].map fun c ↦ [c])
    repCerts[18].1 repCerts[18].2.1 repCerts[18].2.2.1 repCerts[18].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_19 : checkCert (characterCoefficients[19].map fun c ↦ [c])
    repCerts[19].1 repCerts[19].2.1 repCerts[19].2.2.1 repCerts[19].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_20 : checkCert (characterCoefficients[20].map fun c ↦ [c])
    repCerts[20].1 repCerts[20].2.1 repCerts[20].2.2.1 repCerts[20].2.2.2 = true := by
  decide +kernel

theorem repCert_ok_21 : checkCert (characterCoefficients[21].map fun c ↦ [c])
    repCerts[21].1 repCerts[21].2.1 repCerts[21].2.2.1 repCerts[21].2.2.2 = true := by
  decide +kernel

theorem repCerts_ok (j : Fin 22) : checkCert (characterCoefficients[j].map fun c ↦ [c])
    repCerts[j].1 repCerts[j].2.1 repCerts[j].2.2.1 repCerts[j].2.2.2 = true := by
  fin_cases j
  exacts [repCert_ok_0, repCert_ok_1, repCert_ok_2, repCert_ok_3, repCert_ok_4, repCert_ok_5, repCert_ok_6, repCert_ok_7, repCert_ok_8, repCert_ok_9, repCert_ok_10, repCert_ok_11, repCert_ok_12, repCert_ok_13, repCert_ok_14, repCert_ok_15, repCert_ok_16, repCert_ok_17, repCert_ok_18, repCert_ok_19, repCert_ok_20, repCert_ok_21]

set_option maxRecDepth 100000 in
theorem diskCert_ok_0 : checkCert diskCerts[0].1 0 diskCerts[0].2.1
    diskCerts[0].2.2.1 diskCerts[0].2.2.2 = true := by
  decide +kernel

theorem diskCert_ok_1 : checkCert diskCerts[1].1 0 diskCerts[1].2.1
    diskCerts[1].2.2.1 diskCerts[1].2.2.2 = true := by
  decide +kernel

theorem diskCerts_ok (j : Fin 2) : checkCert diskCerts[j].1 0 diskCerts[j].2.1
    diskCerts[j].2.2.1 diskCerts[j].2.2.2 = true := by
  fin_cases j
  exacts [diskCert_ok_0, diskCert_ok_1]

theorem evB_coeffs (cs : List ℤ) :
    evB tL bL (cs.map fun c ↦ [c]) = aeval bL (polynomialFromCoefficients cs) := by
  induction cs with
  | nil => simp [evB, polynomialFromCoefficients]
  | cons a cs ih => simp [evB, evT, polynomialFromCoefficients, ih]

theorem coord_of_checkCert {a : List (List ℤ)} {n E : ℕ} {σ τ : List (List ℤ)}
    (h : checkCert a n E σ τ = true) :
    IsCoord bL tL (evB tL bL a) n (eBits E) (fBit E) := by
  obtain ⟨h1, h2⟩ := checkCert_sound bL_hyp.two_eq bL_hyp.trace bL_pow_five_rad h
  refine coord_of_cert bL_hyp (σ := evB tL bL σ) ?_ h1
  intro hb
  exact ndvd_of_dvd_sub_one bL_hyp h2 (dvd_mul_of_dvd_left hb _)

theorem dyadicChi_classRepresentative (j : Fin 22) :
    (dyadicChi (classRepresentative j)).toAdd =
      pack (repCerts[j].1 : ZMod 2) (eBits repCerts[j].2.1) (fBit repCerts[j].2.1) := by
  have hc := coord_of_checkCert (repCerts_ok j)
  rw [evB_coeffs] at hc
  have hne : integralRepresentative j ≠ 0 := integralRepresentative_ne_zero j
  have hK : algebraMap OL ElevenSelmerField (integralRepresentative j) ≠ 0 :=
    (classRepresentative j).ne_zero
  have hu : classRepresentative j = Units.mk0 _ hK := Units.ext rfl
  rw [dyadicChi, hu, chi_algebraMap bL_hyp hne hK, chiA_spec bL_hyp hne hc]
  rfl

set_option maxRecDepth 100000 in
theorem columns_check (j : Fin 22) :
    changeMatrix *ᵥ pack (repCerts[j].1 : ZMod 2) (eBits repCerts[j].2.1) (fBit repCerts[j].2.1) =
      fun i ↦ localization i j :=
  (by decide +kernel : ∀ j : Fin 22, changeMatrix *ᵥ pack (repCerts[j].1 : ZMod 2)
    (eBits repCerts[j].2.1) (fBit repCerts[j].2.1) = fun i ↦ localization i j) j

/-- **The 22 column identities required by `ElevenDyadicDescent` (B38) and B56.** -/
theorem dyadicCharacter_columns (j : Fin 22) :
    (dyadicCharacter (classRepresentative j)).toAdd = fun i ↦ localization i j := by
  rw [dyadicCharacter, MonoidHom.comp_apply, changeHom_toAdd, dyadicChi_classRepresentative]
  exact columns_check j

/-- The character kills squares. -/
theorem dyadicCharacter_sq (x : ElevenSelmerFieldˣ) : dyadicCharacter (x^2) = 1 := by
  rw [map_pow, sq_eq_one]

/-- **Square criterion (completion-free form).** If the character of `x` vanishes, then
`x c² = b^(2m) y` with `c ≠ 0` and `y` a `b`-unit that is a square modulo every power of `b`. -/
theorem dyadicCharacter_eq_zero_sq (x : ElevenSelmerFieldˣ) (h : (dyadicCharacter x).toAdd = 0)
    (N : ℕ) : ∃ (c y ρ : OL) (m : ℕ), c ≠ 0 ∧ ¬ bL ∣ y ∧
      (x : ElevenSelmerField) * (algebraMap OL ElevenSelmerField c)^2 =
        algebraMap OL ElevenSelmerField (bL^(2*m) * y) ∧ bL^N ∣ y - ρ^2 := by
  have h0 : dyadicChi x = 1 := by
    rw [dyadicCharacter, MonoidHom.comp_apply, changeHom_toAdd] at h
    exact Multiplicative.toAdd.injective (changeMatrix_injective h)
  exact chi_eq_one_sq bL_hyp x h0 N

set_option maxRecDepth 100000 in
theorem disk_columns_check (j : Fin 2) :
    changeMatrix *ᵥ (Multiplicative.ofAdd (pack ((0 : ℕ) : ZMod 2) (eBits diskCerts[j].2.1)
      (fBit diskCerts[j].2.1))).toAdd = ![targetA, targetB] j :=
  (by decide +kernel : ∀ j : Fin 2, changeMatrix *ᵥ (Multiplicative.ofAdd (pack ((0 : ℕ) : ZMod 2)
    (eBits diskCerts[j].2.1) (fBit diskCerts[j].2.1))).toAdd = ![targetA, targetB] j) j

/-- The direct and halved disk representatives (reductions modulo `2¹¹` of the B39 disk
elements) have the two target vectors, and so has every nonzero integer congruent to one of
them modulo `b¹¹`. -/
theorem dyadicCharacter_disk (j : Fin 2) (a : OL) (ha : a ≠ 0)
    (hcong : bL^11 ∣ a - evB tL bL diskCerts[j].1) :
    (dyadicCharacter (Units.mk0 (algebraMap OL ElevenSelmerField a)
      (by simpa using ha))).toAdd = ![targetA, targetB] j := by
  have hc := coord_congr bL_hyp (coord_of_checkCert (diskCerts_ok j)) hcong
  rw [dyadicCharacter, MonoidHom.comp_apply, changeHom_toAdd, dyadicChi,
    chi_algebraMap bL_hyp ha, chiA_spec bL_hyp ha hc]
  exact disk_columns_check j


/-- The exact chart labels `A = 25(1-b²)² - 10πb²(1-b²)` and `B = A + 2π²b⁴` (π = 2 - t), as
lists in `ℤ[t][b]`. -/
def chartLists : Vector (List (List ℤ)) 2 := #v[
  [[25], [], [-70, 10], [], [45, -10]],
  [[25], [], [-70, 10], [], [53, -18, 2]]]

/-- Certificates `(E, σ, τ)` for the two chart labels, generated by `b54/glob.gp`. -/
def chartCerts : Vector (ℕ × List (List ℤ) × List (List ℤ)) 2 := #v[
  (0b00110101101000000000000000, [[1, 0, 0, 0, 0], [2046, 0, 6, 0, 2046], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]], [[1329, 1024, 1072, 1584, 1600], [24, 1584, 480, 1248, 1320], [582, 1960, 1584, 216, 1640], [860, 32, 796, 832, 1340], [721, 832, 320, 1152, 704]]),
  (0b01011101101000000000000000, [[1, 0, 0, 0, 0], [2046, 0, 6, 0, 2046], [1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]], [[1329, 1024, 1072, 1584, 1600], [24, 1584, 480, 1248, 1320], [582, 1960, 1584, 216, 1640], [860, 32, 796, 832, 1340], [721, 832, 320, 1152, 704]])]

theorem chartCert_ok_0 : checkCert chartLists[0] 0 chartCerts[0].1 chartCerts[0].2.1
    chartCerts[0].2.2 = true := by
  decide +kernel

theorem chartCert_ok_1 : checkCert chartLists[1] 0 chartCerts[1].1 chartCerts[1].2.1
    chartCerts[1].2.2 = true := by
  decide +kernel

theorem chartCerts_ok (j : Fin 2) : checkCert chartLists[j] 0 chartCerts[j].1 chartCerts[j].2.1
    chartCerts[j].2.2 = true := by
  fin_cases j
  exacts [chartCert_ok_0, chartCert_ok_1]

theorem chart_columns_check (j : Fin 2) :
    changeMatrix *ᵥ (Multiplicative.ofAdd (pack ((0 : ℕ) : ZMod 2) (eBits chartCerts[j].1)
      (fBit chartCerts[j].1))).toAdd = ![targetA, targetB] j :=
  (by decide +kernel : ∀ j : Fin 2, changeMatrix *ᵥ (Multiplicative.ofAdd (pack ((0 : ℕ) : ZMod 2)
    (eBits chartCerts[j].1) (fBit chartCerts[j].1))).toAdd = ![targetA, targetB] j) j

theorem IsCoord.ne_zero {A : Type*} [CommRing A] [IsDomain A] {b t ε : A} (H : Hyp b t ε)
    {a : A} {n : ℕ} {e : Fin 5 → Fin 5 → ZMod 2} {f : ZMod 2} (h : IsCoord b t a n e f) : a ≠ 0 := by
  obtain ⟨y, rfl, hy, -⟩ := h
  exact mul_ne_zero (pow_ne_zero n H.prime.ne_zero) (fun h0 ↦ hy (h0 ▸ dvd_zero b))

theorem evB_chart (R : Type*) [CommRing R] (t b : R) :
    evB t b chartLists[0] = 25*(1-b^2)^2 - 10*(2-t)*b^2*(1-b^2) ∧
    evB t b chartLists[1] = 25*(1-b^2)^2 - 10*(2-t)*b^2*(1-b^2) + 2*(2-t)^2*b^4 := by
  constructor <;> (simp [chartLists, evB, evT]; ring)

/-- The global chart label `A_glob` in `𝓞 L`. -/
noncomputable def chartA : OL := 25*(1-bL^2)^2 - 10*(2-tL)*bL^2*(1-bL^2)

/-- The global chart label `B_glob = A_glob + 2π²b⁴` in `𝓞 L`. -/
noncomputable def chartB : OL := chartA + 2*(2-tL)^2*bL^4

theorem chart_coord (j : Fin 2) :
    IsCoord bL tL (![chartA, chartB] j) 0 (eBits chartCerts[j].1) (fBit chartCerts[j].1) := by
  have hc := coord_of_checkCert (chartCerts_ok j)
  fin_cases j
  · simpa [(evB_chart OL tL bL).1, chartA] using hc
  · simpa [(evB_chart OL tL bL).2, chartA, chartB] using hc

/-- **The exact chart labels have the two target vectors** (`targetA` for `A_glob`, `targetB`
for `B_glob`). -/
theorem dyadicCharacter_chart (j : Fin 2) :
    (dyadicCharacter (Units.mk0 (algebraMap OL ElevenSelmerField (![chartA, chartB] j))
      (fun h ↦ (chart_coord j).ne_zero bL_hyp
        (IsFractionRing.injective OL ElevenSelmerField (h.trans (map_zero _).symm))))).toAdd =
      ![targetA, targetB] j := by
  have hc := chart_coord j
  rw [dyadicCharacter, MonoidHom.comp_apply, changeHom_toAdd, dyadicChi,
    chi_algebraMap bL_hyp (hc.ne_zero bL_hyp), chiA_spec bL_hyp (hc.ne_zero bL_hyp) hc]
  exact chart_columns_check j

/-! ### Consequences for the descent (B38) -/

/-- No supported global square class has either disk target, assuming class number one. -/
theorem dyadic_targets_excluded (hcl : classNumber ElevenSelmerField = 1)
    (x : ElevenSelmerFieldˣ)
    (hx : ElevenSelmerUnits.squareClass _ x ∈ ElevenSelmerUnits.Supported elevenSelmerSupport) :
    (dyadicCharacter x).toAdd ≠ targetA ∧ (dyadicCharacter x).toAdd ≠ targetB :=
  ElevenDyadicDescent.supported_targets_excluded dyadicCharacter dyadicCharacter_columns hcl x hx

/-- On supported classes of square relative norm, a vanishing character detects global squares. -/
theorem dyadic_square_of_zero_and_norm (hcl : classNumber ElevenSelmerField = 1)
    (x : ElevenSelmerFieldˣ)
    (hx : ElevenSelmerUnits.squareClass _ x ∈ ElevenSelmerUnits.Supported elevenSelmerSupport)
    (hnorm : IsSquare (Algebra.norm ElevenRealField (x : ElevenSelmerField)))
    (hzero : (dyadicCharacter x).toAdd = 0) : IsSquare x :=
  ElevenDyadicDescent.supported_square_of_zero_and_norm dyadicCharacter dyadicCharacter_columns
    hcl x hx hnorm hzero

end Concrete

end Proofs.Beal.ElevenDyadicSquares
