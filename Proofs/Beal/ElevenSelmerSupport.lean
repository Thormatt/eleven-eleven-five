module

public import Proofs.Beal.ElevenSelmerUnits
public import Proofs.Beal.ElevenDyadicPrime
public import Proofs.Beal.ElevenPrimeFive
public import Proofs.Beal.ElevenPrimeEleven
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Ideal.Int

/-! # The finite primes used in the descent over the degree-25 Selmer field -/

@[expose] public section

namespace Proofs.Beal

open IsDedekindDomain NumberField
open scoped NumberField

local notation "OL" => 𝓞 ElevenSelmerField
local notation "Places" => HeightOneSpectrum OL

/-- The finite places of the descent field above `(p)` in `ℤ`. -/
noncomputable def elevenSelmerPlacesAbove (p : ℤ) : Finset Places :=
  ((Algebra.QuasiFinite.finite_primesOver (S := OL) (Ideal.span {p})).preimage
    HeightOneSpectrum.asIdeal_injective.injOn).toFinset

@[simp] theorem mem_elevenSelmerPlacesAbove (v : Places) (p : ℤ) :
    v ∈ elevenSelmerPlacesAbove p ↔ v.asIdeal ∈ (Ideal.span {p}).primesOver OL := by
  simp [elevenSelmerPlacesAbove]

/-- All finite places over the rational primes 2, 5 and 11. -/
noncomputable def elevenSelmerSupport : Finset Places := by
  classical
  exact elevenSelmerPlacesAbove 2 ∪ elevenSelmerPlacesAbove 5 ∪ elevenSelmerPlacesAbove 11

@[simp] theorem mem_elevenSelmerSupport (v : Places) : v ∈ elevenSelmerSupport ↔
    v.asIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver OL ∨
    v.asIdeal ∈ (Ideal.span {(5 : ℤ)}).primesOver OL ∨
    v.asIdeal ∈ (Ideal.span {(11 : ℤ)}).primesOver OL := by
  classical
  simp [elevenSelmerSupport]

private theorem above_prime_iff_mem (v : Places) (p : ℕ) [Fact p.Prime] :
    v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver OL ↔ (p : OL) ∈ v.asIdeal := by
  constructor
  · intro h
    let _ := h.2
    simpa using (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) p).mp
      (Ideal.subset_span (Set.mem_singleton _))
  · intro h
    refine ⟨v.isPrime, ⟨(Int.ideal_span_isMaximal_of_prime p).eq_of_le
      (Ideal.IsPrime.under ℤ v.asIdeal).ne_top ?_⟩⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
    simpa using h

/-- The same support can be tested by membership of 110 in the prime ideal. -/
theorem mem_elevenSelmerSupport_iff_110_mem (v : Places) :
    v ∈ elevenSelmerSupport ↔ (110 : OL) ∈ v.asIdeal := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [mem_elevenSelmerSupport, show (110 : OL) = 2 * (5 * 11) by norm_num,
    v.isPrime.mul_mem_iff_mem_or_mem, v.isPrime.mul_mem_iff_mem_or_mem]
  exact or_congr (above_prime_iff_mem v 2) (or_congr (above_prime_iff_mem v 5) (above_prime_iff_mem v 11))

private theorem elevenSelmerPlacesAbove_card (p : ℤ) (hp : p ≠ 0) :
    (elevenSelmerPlacesAbove p).card = ((Ideal.span {p}).primesOver OL).ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun v _ => v.asIdeal) (fun v hv => (mem_elevenSelmerPlacesAbove v p).mp hv)
  · intro v w _ _ heq
    exact HeightOneSpectrum.ext heq
  · intro Q hQ
    have hv : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simpa using hp) hQ
    let v : Places := ⟨Q, hQ.1, hv⟩
    exact ⟨v, (mem_elevenSelmerPlacesAbove v p).mpr hQ, rfl⟩

private theorem elevenSelmerPlacesAbove_disjoint (p q : ℤ) (h : ¬q ∣ p) :
    Disjoint (elevenSelmerPlacesAbove p) (elevenSelmerPlacesAbove q) := by
  apply Finset.disjoint_left.mpr
  intro v hvp hvq
  have hp := ((mem_elevenSelmerPlacesAbove v p).mp hvp).2.over
  have hq := ((mem_elevenSelmerPlacesAbove v q).mp hvq).2.over
  have hmem : p ∈ Ideal.span {q} := (hp.trans hq.symm) ▸ Ideal.mem_span_singleton_self p
  exact h (Ideal.mem_span_singleton.mp hmem)

/-- There are exactly seven finite places of the descent field above 2, 5 and 11. -/
theorem elevenSelmerSupport_card : elevenSelmerSupport.card = 7 := by
  classical
  have h25 := elevenSelmerPlacesAbove_disjoint 2 5 (by decide)
  have h211 := elevenSelmerPlacesAbove_disjoint 2 11 (by decide)
  have h511 := elevenSelmerPlacesAbove_disjoint 5 11 (by decide)
  rw [elevenSelmerSupport, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h211, h511⟩),
    Finset.card_union_of_disjoint h25, elevenSelmerPlacesAbove_card 2 (by decide),
    elevenSelmerPlacesAbove_card 5 (by decide), elevenSelmerPlacesAbove_card 11 (by decide),
    eleven_primesOver_two_ncard, eleven_primesOver_five_ncard, elevenSelmer_ncard_primesOver_eleven]

theorem elevenSelmerSupport_card_le : elevenSelmerSupport.card ≤ 7 := elevenSelmerSupport_card.le

open ElevenSelmerUnits

/-- A field element represents a supported square class exactly when its order is even
at each prime ideal not containing 110. -/
theorem squareClass_mem_elevenSelmerSupport_iff (x : ElevenSelmerFieldˣ) :
    squareClass _ x ∈ Supported elevenSelmerSupport ↔
    ∀ v : Places, (110 : OL) ∉ v.asIdeal → 2 ∣ ord v x := by
  constructor
  · intro hx v hv
    exact even_orders_of_selmer elevenSelmerSupport x hx v (mt (mem_elevenSelmerSupport_iff_110_mem v).mp hv)
  · intro h v hv
    have hd := h v (mt (mem_elevenSelmerSupport_iff_110_mem v).mpr hv)
    have hv' : (2 : ℤ) ∣ (v.valuationOfNeZero x).toAdd := by simpa [ord] using hd
    apply Multiplicative.toAdd.injective
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hv'

/-- With class number one, the concrete group unramified away from 110 has at most 2²² elements. -/
theorem elevenSelmerSupport_squareClass_bound (hcl : classNumber ElevenSelmerField = 1) :
    Finite (Supported elevenSelmerSupport) ∧ Nat.card (Supported elevenSelmerSupport) ≤ 2 ^ 22 :=
  elevenSelmer_cardinal_bound hcl elevenSelmerSupport elevenSelmerSupport_card_le

/-- Given independent local images, the 22 supplied supported classes span the group for 110. -/
theorem elevenSelmerSupport_spans_of_local_images (hcl : classNumber ElevenSelmerField = 1)
    (a : Fin 22 → ElevenSelmerFieldˣ) (hs : ∀ i, squareClass _ (a i) ∈ Supported elevenSelmerSupport)
    {D : Type*} [CommGroup D] (φ : ElevenSelmerFieldˣ →* D) (hφ : ∀ z, φ (z ^ 2) = 1)
    (hi : ∀ e : Fin 22 → ZMod 2, (∏ i, φ (a i) ^ (e i).val) = 1 → e = 0)
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported elevenSelmerSupport) :
    ∃ (e : Fin 22 → ZMod 2) (y : ElevenSelmerFieldˣ), x = squareWord a e * y ^ 2 :=
  elevenSelmer_spans_of_local_images hcl elevenSelmerSupport elevenSelmerSupport_card_le a hs φ hφ hi x hx

end Proofs.Beal
