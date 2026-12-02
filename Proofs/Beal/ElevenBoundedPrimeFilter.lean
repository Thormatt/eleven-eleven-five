module

public import Proofs.Beal.ElevenBoundedPrimeFamily
public import Proofs.Beal.ElevenPrimeDegreeFilter

/-! # Rational primes that can support a bounded prime ideal

Outside the two classes ±1 modulo 11, primes greater than 11 have residue
degree at least five. The norm cutoff 70,000 consequently excludes them.
-/

@[expose] public section

namespace Proofs.Beal.ElevenBoundedPrimeFilter

open IsDedekindDomain
open scoped NumberField

local notation "O" => 𝓞 ElevenSelmerField

/-- Rational-prime filter for the 70,000 cutoff. -/
def admissible (p : ℕ) : Prop := p ≤ 11 ∨ p % 11 = 1 ∨ p % 11 = 10

/-- The fifth power of the rational prime already exceeds the norm cutoff. -/
theorem absNorm_gt_of_inertiaDeg (p : ℕ) [Fact p.Prime] (P : Ideal O)
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (hp : 11 < p) (hf : 5 ≤ P.inertiaDeg ℤ) :
    70000 < P.absNorm := by
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  rw [← Ideal.pow_inertiaDeg p P]
  calc
    70000 < 12^5 := by decide
    _ ≤ p^5 := Nat.pow_le_pow_left hp 5
    _ ≤ p^(P.inertiaDeg ℤ) := Nat.pow_le_pow_right (by omega) hf

/-- No ideal above a prime excluded by the cyclotomic residue condition meets the cutoff. -/
theorem absNorm_gt_of_nonresidue (p : ℕ) [Fact p.Prime] (P : Ideal O)
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (hp : 11 < p)
    (h₁ : p % 11 ≠ 1) (h₁₀ : p % 11 ≠ 10) : 70000 < P.absNorm :=
  absNorm_gt_of_inertiaDeg p P hP hp (elevenSelmer_five_le_inertiaDeg p P hP hp h₁ h₁₀)

theorem admissible_of_absNorm_le (p : ℕ) [Fact p.Prime] (P : Ideal O)
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (hB : P.absNorm ≤ 70000) :
    admissible p := by
  by_contra h
  simp only [admissible, not_or, not_le] at h
  exact (absNorm_gt_of_nonresidue p P hP h.1 h.2.1 h.2.2).not_ge hB

/-- Certificate families need only cover the admitted rational primes. -/
theorem principal_of_admissible_prime_families
    (checks : ∀ p : ℕ, p.Prime → p ≤ 70000 → admissible p → ∀ P : Ideal O,
      P ∈ (Ideal.span {(p : ℤ)}).primesOver O → P.absNorm ≤ 70000 → Submodule.IsPrincipal P)
    (v : HeightOneSpectrum O) (hv : v.asIdeal.absNorm ≤ 70000) :
    Submodule.IsPrincipal v.asIdeal := by
  apply ElevenBoundedPrimeFamily.principal_of_prime_families _ v hv
  intro p hp hb P hP hB
  let : Fact p.Prime := ⟨hp⟩
  exact checks p hp hb (admissible_of_absNorm_le p P hP hB) P hP hB

end Proofs.Beal.ElevenBoundedPrimeFilter
