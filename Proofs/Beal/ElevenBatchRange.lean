module

public import Proofs.Beal.ElevenBoundedPrimeFilter
public import Proofs.Beal.ElevenPrimeBatch

/-! # Certified coverage of an interval of rational primes

Each omitted integer must either fail the cyclotomic condition, be smaller than two,
or have an explicit proper divisor. Trial division is required only for those integers
that survive the other checks. This test never has to certify primality of a listed integer.
-/

@[expose] public section

namespace Proofs.Beal.ElevenBatchRange

open NumberField ElevenBoundedPrimeFilter ElevenPrimeBatch
open scoped NumberField

local notation "O" => 𝓞 ElevenSelmerField

def covers (ps : List ℕ) (p : ℕ) : Bool :=
  decide (p < 2) || decide (11 < p ∧ p % 11 ≠ 1 ∧ p % 11 ≠ 10) || ps.contains p ||
    (List.range 265).any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0))

/-- Check every integer in the half-open interval [start, start + width). The search for a
proper divisor through 264 suffices for composites up to 70,000. -/
def checkMembers (start width : ℕ) (ps : List ℕ) : Bool :=
  (List.range width).all fun i => covers ps (start + i)

theorem checkMembers_sound {start width : ℕ} {ps : List ℕ} (h : checkMembers start width ps = true)
    (i : Fin width) (hp : (start + i.val).Prime) (ha : admissible (start + i.val)) :
    start + i.val ∈ ps := by
  have hc := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.any_eq_true] at hc
  rcases hc with ((hs | hm) | hmem) | ⟨d, _, hd, hlt, hrem⟩
  · exact False.elim (hs.not_ge hp.two_le)
  · rcases ha with hs | h₁ | h₁₀
    · exact False.elim (hm.1.not_ge hs)
    · exact False.elim (hm.2.1 h₁)
    · exact False.elim (hm.2.2 h₁₀)
  · exact hmem
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hrem) with h1 | he
    · omega
    · omega

/-- Principality on a half-open interval follows from the batch and completeness of its
list of admissible rational primes in that interval. -/
theorem range_principal {start width : ℕ} {records : List PrimeRecord}
    (hcheck : checkBatch 70000 records = true)
    (hmem : ∀ i : Fin width, (start + i.val).Prime → admissible (start + i.val) →
      start + i.val ∈ records.map PrimeRecord.p)
    (p : ℕ) [hp : Fact p.Prime] (hlo : start ≤ p) (hhi : p < start + width)
    (P : Ideal O) (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (hbound : P.absNorm ≤ 70000) :
    Submodule.IsPrincipal P := by
  let i : Fin width := ⟨p - start, by omega⟩
  have he : start + i.val = p := by dsimp [i]; omega
  have hm := hmem i
  rw [he] at hm
  exact checkBatch_principal hcheck p (hm hp.out (admissible_of_absNorm_le p P hP hbound)) P hP hbound

/-- Both numerical premises of the interval theorem can be discharged by the kernel. -/
theorem range_principal_of_checks {start width : ℕ} {records : List PrimeRecord}
    (hcheck : checkBatch 70000 records = true)
    (hmem : checkMembers start width (records.map PrimeRecord.p) = true)
    (p : ℕ) [Fact p.Prime] (hlo : start ≤ p) (hhi : p < start + width)
    (P : Ideal O) (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O) (hbound : P.absNorm ≤ 70000) :
    Submodule.IsPrincipal P :=
  range_principal hcheck (checkMembers_sound hmem) p hlo hhi P hP hbound

end Proofs.Beal.ElevenBatchRange
