module

public import Proofs.Beal.ElevenResidual
public import Solution

/-! Statement check, run by `repro/reproduce.sh`.

1. The residual statement in the form drafted for formal-conjectures' Beal file (`IsPrimitiveSolution`
   unfolded), closed by the project theorem.
2. The full equation x¹¹ + y¹¹ = z⁵, deduced from the statements of Chen–Koutsianas (Thm 1.1) and
   Billerey–Chen–Dieulefait–Freitas (Thm 1.5), which are taken as hypotheses `CK` and `BCDF`.
   This part is conditional on those two results and is not part of the Comparator check.

The axioms of each declaration are printed below. -/

public section

namespace BealConjecture

def IsPrimitiveSolution (x y z : ℕ) (a b c : ℤ) : Prop :=
  a * b * c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a ^ x + b ^ y = c ^ z

-- The residual statement.
theorem beal_conjecture.variants.eleven_eleven_five_residual (a b c : ℤ)
    (h : IsPrimitiveSolution 11 11 5 a b c) (h10 : (10 : ℤ) ∣ a * b) :
    (11 : ℤ) ∣ a + b :=
  Proofs.Beal.ElevenResidual.eleven_residual a b c h h10

-- The two papers' theorems, kept as hypotheses.
def CK : Prop := ∀ (n : ℕ) (hn : 3 ≤ n) (a b c : ℤ)
    (h : IsPrimitiveSolution n n 5 a b c), (2 : ℤ) ∣ a * b ↔ (5 : ℤ) ∣ a * b
def BCDF : Prop := ∀ (n : ℕ) (hn : 2 ≤ n) (a b c : ℤ)
    (h : IsPrimitiveSolution 11 11 n a b c), ¬ (2 : ℤ) ∣ a + b ∧ ¬ (11 : ℤ) ∣ a + b

/-- Full (11,11,5), conditional only on two results from the literature. -/
theorem eleven_eleven_five_of_papers (hCK : CK) (hB : BCDF) (a b c : ℤ) :
    ¬ IsPrimitiveSolution 11 11 5 a b c := by
  have key : (∀ a b c : ℤ, ¬ IsPrimitiveSolution 11 11 5 a b c) ↔
      (∀ (a b c : ℤ) (h : IsPrimitiveSolution 11 11 5 a b c) (h10 : (10 : ℤ) ∣ a * b), (11 : ℤ) ∣ a + b) := by
    refine ⟨fun hfull a b c h _ => (hfull a b c h).elim, fun hres a b c h => ?_⟩
    obtain ⟨-, hg, he⟩ := id h
    have hB' := hB 5 (by norm_num) a b c h
    have hCK' := hCK 11 (by norm_num) a b c h
    -- `x + y` is odd, so exactly one of `x, y` is even, so `2 ∣ xy`, so `5 ∣ xy`.
    have h2 : (2 : ℤ) ∣ a * b := by
      rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
      · exfalso
        have hc : (2 : ℤ) ∣ c := Int.prime_two.dvd_of_dvd_pow
          (he ▸ dvd_add (dvd_pow ha.two_dvd (by norm_num)) (dvd_pow hb.two_dvd (by norm_num)))
        have h2g : (2 : ℤ) ∣ (Int.gcd (Int.gcd a b) c : ℤ) :=
          Int.dvd_coe_gcd (Int.dvd_coe_gcd ha.two_dvd hb.two_dvd) hc
        rw [hg] at h2g
        norm_num at h2g
      · exact dvd_mul_of_dvd_left ha.two_dvd _
      · exact dvd_mul_of_dvd_right hb.two_dvd _
      · exact (hB'.1 (ha.add_odd hb).two_dvd).elim
    have h5 : (5 : ℤ) ∣ a * b := hCK'.mp h2
    have h10 : (10 : ℤ) ∣ a * b := by
      have : IsCoprime (2 : ℤ) 5 := by rw [Int.isCoprime_iff_gcd_eq_one]; rfl
      simpa using this.mul_dvd h2 h5
    exact hB'.2 (hres a b c h h10)
  exact key.mpr beal_conjecture.variants.eleven_eleven_five_residual a b c

end BealConjecture

#print axioms ElevenElevenFive.residual_case
#print axioms BealConjecture.beal_conjecture.variants.eleven_eleven_five_residual
#print axioms BealConjecture.eleven_eleven_five_of_papers
#print axioms Proofs.Beal.ElevenResidual.eleven_residual
#print axioms Proofs.Beal.ElevenResidual.classNumber_odd
#print axioms Proofs.Beal.ElevenWeilProved.b15_weil
#print axioms Proofs.Beal.ElevenB15Gap.characterGap
#print axioms Proofs.Beal.ElevenArchiveBound.bounded_prime_principal
#print axioms Proofs.Beal.ElevenPrimeExtension.bounded_prime_principal
#print axioms Proofs.Beal.ElevenChartResidual.eleven_residual_of_odd
