module

public import Proofs.Beal.ElevenBoundedPrimeFilter
public import Proofs.Beal.ElevenResidueTags

/-! # Extending the norm bound from 70,000 to 150,000 -/

@[expose] public section

namespace Proofs.Beal.ElevenPrimeExtension

open NumberField IsDedekindDomain ElevenBoundedPrimeFilter ElevenResidueTags
open scoped NumberField

local notation "O" => 𝓞 ElevenSelmerField

theorem admissible_of_norm_le (p : ℕ) [Fact p.Prime] (P : Ideal O)
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (h : P.absNorm ≤ 150000) :
    admissible p := by
  by_contra ha
  simp only [admissible, not_or, not_le] at ha
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hf := elevenSelmer_five_le_inertiaDeg p P hP ha.1 ha.2.1 ha.2.2
  have hbig : 150000 < P.absNorm := calc
    150000 < 12 ^ 5 := by decide
    _ ≤ p ^ 5 := Nat.pow_le_pow_left ha.1 5
    _ ≤ p ^ (P.inertiaDeg ℤ) := Nat.pow_le_pow_right (by omega) hf
    _ = P.absNorm := Ideal.pow_inertiaDeg p P
  omega

/-- At the newly added rational primes, every norm below the new bound has degree one. -/
theorem norm_eq_prime {p : ℕ} [Fact p.Prime] (hp : 70000 < p) (P : Ideal O)
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (h : P.absNorm ≤ 150000) :
    P.absNorm = p := by
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hn := Ideal.pow_inertiaDeg p P
  have hpos : 0 < P.inertiaDeg ℤ := P.inertiaDeg_pos ℤ
  have hlt : P.inertiaDeg ℤ < 2 := by
    by_contra! hf
    have hbig : 150000 < P.absNorm := calc
      150000 < 70001 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
      _ ≤ p ^ (P.inertiaDeg ℤ) := Nat.pow_le_pow_right (by omega) hf
      _ = P.absNorm := hn
    omega
  simpa [show P.inertiaDeg ℤ = 1 by omega] using hn.symm

theorem principal_of_checked_tags {p : ℕ} [Fact p.Prime] (hp : 70000 < p)
    {tags : List (ℤ × ElevenArchiveFamily.Witness)} {cert : ElevenResidueCertificate.Certificate}
    (ok : familyChecked p tags cert = true) (P : Ideal O) (hn : P.absNorm = p) :
    Submodule.IsPrincipal P := by
  have good : (14080 : ZMod p) ≠ 0 := by
    change ((14080 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨t, _, ht⟩ := familyChecked_cover good ok P hn
  exact ⟨t.2.element, ht⟩

/-- Transport the numeric data to the prime supplied by the range proof. -/
theorem principal_of_member {p r : ℕ} [Fact p.Prime] (he : p = r) (hr : 70000 < r)
    {tags : List (ℤ × ElevenArchiveFamily.Witness)} {cert : ElevenResidueCertificate.Certificate}
    (ok : familyChecked r tags cert = true) (P : Ideal O) (hn : P.absNorm = p) :
    Submodule.IsPrincipal P := by
  cases he
  exact principal_of_checked_tags hr ok P hn

/-- An interval gives one divisor per position. At an admitted index either the prime is
recorded, or the supplied proper divisor certifies compositeness. -/
def memberChecks (start : ℕ) (ps ds : List ℕ) : Bool :=
  ds.zipIdx.all fun (d, i) =>
    let p := start + i
    decide (11 < p ∧ p % 11 ≠ 1 ∧ p % 11 ≠ 10) || ps.contains p ||
      decide (1 < d ∧ d < p ∧ p % d = 0)

theorem memberChecks_sound {start : ℕ} {ps ds : List ℕ}
    (ok : memberChecks start ps ds = true) {p : ℕ} (hp : p.Prime)
    (ha : admissible p) (hlo : start ≤ p) (hhi : p < start + ds.length) : p ∈ ps := by
  let i := p - start
  have hi : i < ds.length := by dsimp [i]; omega
  have hmem : (ds[i], i) ∈ ds.zipIdx := by simp [List.mem_zipIdx_iff_getElem?, hi]
  have hc := List.all_eq_true.mp ok (ds[i], i) hmem
  have he : start + i = p := by dsimp [i]; omega
  simp only [he, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc
  rcases hc with ((hb | h) | ⟨hd, hlt, hr⟩)
  · rcases ha with hs | hs | hs <;> omega
  · exact h
  · rcases hp.eq_one_or_self_of_dvd ds[i] (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega

/-- Reuse the old norm bound. The only additional hypotheses concern actual crossings. -/
theorem principal_of_extension
    (baseline : ∀ v : HeightOneSpectrum O, v.asIdeal.absNorm ≤ 70000 →
      Submodule.IsPrincipal v.asIdeal)
    (boundary : ∀ (p : ℕ) [Fact p.Prime], p ≤ 70000 → ∀ P : Ideal O,
      P ∈ (Ideal.span {(p : ℤ)}).primesOver O → 70000 < P.absNorm →
      P.absNorm ≤ 150000 → Submodule.IsPrincipal P)
    (large : ∀ (p : ℕ) [Fact p.Prime], 70000 < p → p ≤ 150000 → admissible p →
      ∀ P : Ideal O, P.absNorm = p → Submodule.IsPrincipal P)
    (v : HeightOneSpectrum O) (h : v.asIdeal.absNorm ≤ 150000) : Submodule.IsPrincipal v.asIdeal := by
  by_cases hold : v.asIdeal.absNorm ≤ 70000
  · exact baseline v hold
  let p := (v.asIdeal.under ℤ).absNorm
  let : NeZero v.asIdeal := ⟨v.ne_bot⟩
  let : Fact p.Prime := ⟨Nat.absNorm_under_prime _⟩
  have hP : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver O :=
    ⟨v.isPrime, Int.liesOver_span_absNorm _⟩
  by_cases hp : p ≤ 70000
  · exact boundary p hp _ hP (by omega) h
  have he := norm_eq_prime (by omega : 70000 < p) _ hP h
  exact large p (by omega) (he ▸ h) (admissible_of_norm_le p _ hP h) _ he

end Proofs.Beal.ElevenPrimeExtension
