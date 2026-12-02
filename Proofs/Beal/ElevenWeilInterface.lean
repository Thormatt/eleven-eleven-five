module

public import Proofs.Beal.ElevenClassCharacterTest
public import Proofs.Beal.ElevenDiscriminantBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The analytic input as one named hypothesis (B82)

The bounded-prime reduction `eleven_residual_of_bounded_primes` needs
`DetectsSigns ElevenSelmerField 70000`: every nontrivial sign character of the ordinary class
group is nontrivial on the class of some prime of norm at most `70000`. The B15 argument obtains
this from an explicit-formula inequality (Belabas–Diaz y Diaz–Friedman, eq. (3)): for every
nontrivial class character `χ`,

  `log |D_L| ≥ A + Σ_{𝔭, j ≥ 1} 4 log q / (1 + q^j) · h(j log q) · Re χ(𝔭)^j`,  `q = N𝔭`,

where `h(t) = H(t/B)` is nonnegative and vanishes for `|t| > 2B`, so only prime powers
`q^j ≤ X := ⌊e^{2B}⌋` contribute.

This file
1. defines the truncated signed prime sum `signedSum L X w ε` as a genuine `Finset` sum over the
   (finitely many) height-one primes of norm `≤ X` and exponents `1 ≤ j` with `N𝔭^j ≤ X`, for an
   abstract weight `w : ℕ → ℕ → ℝ` (meant as `w q j = 4 log q · h(j log q) / (1 + q^j)`);
2. states the analytic input as the hypothesis `WeilInequality L X w A` (not proved here) and
   shows that together with a `NumericGap` it gives `DetectsSigns`;
3. reduces `NumericGap` to one numerical inequality `A + head − tail > log |D_L|` between the
   unsigned head sum (norm `≤ Y`, all signs `+1`) and the unsigned tail sum (norm `> Y`), and
   allows `log |D_L|` to be replaced by any upper bound;
4. specializes to the degree-25 field, giving `eleven_residual_of_weil`.

`WeilInequality L X w A` coincides with the B15 inequality only when `w` is the B15 weight, which
vanishes on prime powers `q^j > X`, so that the truncation loses nothing. That identification,
the analytic proof of the inequality, and the evaluation of the head and tail sums are not part
of this file.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilInterface

open NumberField IsDedekindDomain Finset Proofs.Beal.ElevenClassCharacterTest
open scoped NumberField nonZeroDivisors

section General

variable {L : Type*} [Field L] [NumberField L]

/-- The absolute norm `N𝔭` of a height-one prime. -/
noncomputable abbrev primeNorm (v : HeightOneSpectrum (𝓞 L)) : ℕ := Ideal.absNorm v.asIdeal

variable (L) in
/-- The finite set of height-one primes of norm at most `X`. -/
noncomputable def primesUpTo (X : ℕ) : Finset (HeightOneSpectrum (𝓞 L)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le X).toFinset

@[simp]
theorem mem_primesUpTo {X : ℕ} {v : HeightOneSpectrum (𝓞 L)} :
    v ∈ primesUpTo L X ↔ primeNorm v ≤ X := by
  simp [primesUpTo]

/-- The exponents `j` with `1 ≤ j ≤ X` and `q ^ j ≤ X`. -/
def exponents (X q : ℕ) : Finset ℕ := (Icc 1 X).filter (fun j => q ^ j ≤ X)

@[simp]
theorem mem_exponents {X q j : ℕ} : j ∈ exponents X q ↔ (1 ≤ j ∧ j ≤ X) ∧ q ^ j ≤ X := by
  simp [exponents]

/-- For `q ≥ 2` the cap `j ≤ X` is automatic: the exponent set is exactly
`{j ≥ 1 | q ^ j ≤ X}`. -/
theorem mem_exponents_of_two_le {X q j : ℕ} (hq : 2 ≤ q) :
    j ∈ exponents X q ↔ 1 ≤ j ∧ q ^ j ≤ X := by
  rw [mem_exponents]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  exact ((Nat.lt_pow_self (by omega : 1 < q)).trans_le h.2).le

/-- The norm of a height-one prime is at least `2`, so `mem_exponents_of_two_le` applies. -/
theorem two_le_primeNorm (v : HeightOneSpectrum (𝓞 L)) : 2 ≤ primeNorm v := by
  have h0 : primeNorm v ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have h1 : primeNorm v ≠ 1 := by
    rw [primeNorm, Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

/-- A sign viewed as a real number. -/
def signVal (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

@[simp] theorem signVal_one : signVal 1 = 1 := by simp [signVal]

theorem signVal_eq_one_or (u : ℤˣ) : signVal u = 1 ∨ signVal u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signVal]

/-- The contribution of one prime of norm `q` and sign `u`:
`Σ_{j ∈ exponents X q} w q j · u^j`. -/
noncomputable def primeTerm (X : ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) (u : ℤˣ) : ℝ :=
  ∑ j ∈ exponents X q, w q j * signVal (u ^ j)

/-- The unsigned contribution of one prime of norm `q`: `Σ_{j ∈ exponents X q} w q j`. -/
noncomputable def unsignedTerm (X : ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ exponents X q, w q j

/-- The absolute contribution of one prime of norm `q`: `Σ_{j ∈ exponents X q} |w q j|`. -/
noncomputable def absTerm (X : ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ exponents X q, |w q j|

variable (L) in
/-- The truncated signed prime sum
`S(ε) = Σ_{N𝔭 ≤ X} Σ_{j ≥ 1, N𝔭^j ≤ X} w(N𝔭, j) · ε(𝔭)^j`, a finite sum. -/
noncomputable def signedSum (X : ℕ) (w : ℕ → ℕ → ℝ) (ε : HeightOneSpectrum (𝓞 L) → ℤˣ) : ℝ :=
  ∑ v ∈ primesUpTo L X, primeTerm X w (primeNorm v) (ε v)

variable (L) in
/-- The head sum: primes of norm `≤ Y` (and `≤ X`), all signs `+1`, all powers `N𝔭^j ≤ X`
(including those with `N𝔭^j > Y`). -/
noncomputable def headSum (X : ℕ) (w : ℕ → ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ v ∈ (primesUpTo L X).filter (fun v => primeNorm v ≤ Y), unsignedTerm X w (primeNorm v)

variable (L) in
/-- The tail sum: primes of norm `> Y` (and `≤ X`), unsigned weights, powers `N𝔭^j ≤ X`. -/
noncomputable def tailSum (X : ℕ) (w : ℕ → ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ v ∈ (primesUpTo L X).filter (fun v => ¬ primeNorm v ≤ Y), unsignedTerm X w (primeNorm v)

variable (L) in
/-- The tail sum with absolute weights (equal to `tailSum` when `w ≥ 0`). -/
noncomputable def tailAbsSum (X : ℕ) (w : ℕ → ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ v ∈ (primesUpTo L X).filter (fun v => ¬ primeNorm v ≤ Y), absTerm X w (primeNorm v)

theorem primeTerm_one (X : ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) :
    primeTerm X w q 1 = unsignedTerm X w q := by
  simp [primeTerm, unsignedTerm]

theorem neg_absTerm_le_primeTerm (X : ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) (u : ℤˣ) :
    -absTerm X w q ≤ primeTerm X w q u := by
  rw [absTerm, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases signVal_eq_one_or (u ^ j) with h | h <;> rw [h]
  · linarith [neg_abs_le (w q j)]
  · linarith [le_abs_self (w q j)]

theorem absTerm_of_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ q j, 0 ≤ w q j) (X q : ℕ) :
    absTerm X w q = unsignedTerm X w q := by
  simp [absTerm, unsignedTerm, abs_of_nonneg (hw _ _)]

theorem tailAbsSum_of_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ q j, 0 ≤ w q j) (X Y : ℕ) :
    tailAbsSum L X w Y = tailSum L X w Y := by
  simp [tailAbsSum, tailSum, absTerm_of_nonneg hw]

/-- Splitting the signed sum at the norm `Y` (no relation between `X` and `Y` needed). -/
theorem signedSum_split (X : ℕ) (w : ℕ → ℕ → ℝ) (ε : HeightOneSpectrum (𝓞 L) → ℤˣ) (Y : ℕ) :
    signedSum L X w ε =
      (∑ v ∈ (primesUpTo L X).filter (fun v => primeNorm v ≤ Y),
          primeTerm X w (primeNorm v) (ε v)) +
        ∑ v ∈ (primesUpTo L X).filter (fun v => ¬ primeNorm v ≤ Y),
          primeTerm X w (primeNorm v) (ε v) :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- Signed-tail bound: if `ε` is trivial on primes of norm `≤ Y`, then
`head − tail_abs ≤ S(ε)`. No sign condition on `w` is needed. -/
theorem head_sub_tailAbs_le_signedSum (X : ℕ) (w : ℕ → ℕ → ℝ) (Y : ℕ)
    (ε : HeightOneSpectrum (𝓞 L) → ℤˣ) (hε : ∀ v, primeNorm v ≤ Y → ε v = 1) :
    headSum L X w Y - tailAbsSum L X w Y ≤ signedSum L X w ε := by
  rw [signedSum_split X w ε Y, sub_eq_add_neg, tailAbsSum, ← Finset.sum_neg_distrib]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun v _ => neg_absTerm_le_primeTerm _ _ _ _)
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hε v (Finset.mem_filter.mp hv).2, primeTerm_one]

/-- The same bound with unsigned weights, for `w ≥ 0`. -/
theorem head_sub_tail_le_signedSum {w : ℕ → ℕ → ℝ} (hw : ∀ q j, 0 ≤ w q j) (X Y : ℕ)
    (ε : HeightOneSpectrum (𝓞 L) → ℤˣ) (hε : ∀ v, primeNorm v ≤ Y → ε v = 1) :
    headSum L X w Y - tailSum L X w Y ≤ signedSum L X w ε := by
  rw [← tailAbsSum_of_nonneg hw]
  exact head_sub_tailAbs_le_signedSum X w Y ε hε

/-! ### The interface -/

variable (L) in
/-- **The analytic input** (a named hypothesis, not proved here): for every nontrivial sign
character `χ` of the ordinary class group, `A + S(χ ∘ primeClass) ≤ log |D_L|`.
With `w` the B15 weight (which vanishes on `q^j > X = ⌊e^{2B}⌋`), this is
Belabas–Diaz y Diaz–Friedman eq. (3) for the test function `h(x)/cosh(x/2)`. -/
def WeilInequality (X : ℕ) (w : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ χ : ClassGroup (𝓞 L) →* ℤˣ, χ ≠ 1 →
    A + signedSum L X w (fun v => χ (primeClass v)) ≤ Real.log |(discr L : ℝ)|

variable (L) in
/-- The numerical gap: every sign pattern trivial on primes of norm `≤ Y` violates the
inequality. -/
def NumericGap (X : ℕ) (w : ℕ → ℕ → ℝ) (A : ℝ) (Y : ℕ) : Prop :=
  ∀ ε : HeightOneSpectrum (𝓞 L) → ℤˣ, (∀ v, primeNorm v ≤ Y → ε v = 1) →
    Real.log |(discr L : ℝ)| < A + signedSum L X w ε

/-- Analytic inequality + numerical gap ⇒ `DetectsSigns L Y`. -/
theorem detectsSigns_of_weil {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ} {Y : ℕ}
    (weil : WeilInequality L X w A) (gap : NumericGap L X w A Y) : DetectsSigns L Y := by
  intro χ hχ
  by_contra hcon
  have htriv : ∀ v : HeightOneSpectrum (𝓞 L), primeNorm v ≤ Y → χ (primeClass v) = 1 :=
    fun v hv => by
      by_contra hne
      exact hcon ⟨v, hv, hne⟩
  exact absurd (weil χ hχ) (not_le.mpr (gap _ htriv))

/-! ### Reduction of the numerical gap to the head and tail sums -/

/-- `NumericGap` from `log |D_L| < A + head − tail_abs` (no sign condition on `w`). -/
theorem numericGap_of_abs {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ} {Y : ℕ}
    (h : Real.log |(discr L : ℝ)| < A + headSum L X w Y - tailAbsSum L X w Y) :
    NumericGap L X w A Y := fun ε hε => by
  have := head_sub_tailAbs_le_signedSum X w Y ε hε
  linarith

/-- `NumericGap` from `log |D_L| < A + head − tail` for a nonnegative weight. -/
theorem numericGap_of_nonneg {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ} {Y : ℕ}
    (hw : ∀ q j, 0 ≤ w q j)
    (h : Real.log |(discr L : ℝ)| < A + headSum L X w Y - tailSum L X w Y) :
    NumericGap L X w A Y :=
  numericGap_of_abs (by rwa [tailAbsSum_of_nonneg hw])

/-- `log |D_L| ≤ log D` from `|D_L| ≤ D`. -/
theorem log_abs_discr_le {D : ℕ} (hD : (discr L).natAbs ≤ D) :
    Real.log |(discr L : ℝ)| ≤ Real.log D := by
  have hpos : (0 : ℝ) < |(discr L : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero L)
  refine Real.log_le_log hpos ?_
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast hD

/-- `NumericGap` from an upper bound `D` for `|D_L|` and the numerical inequality
`log D < A + head − tail` (nonnegative weight). -/
theorem numericGap_of_discr_le {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ} {Y D : ℕ}
    (hw : ∀ q j, 0 ≤ w q j) (hD : (discr L).natAbs ≤ D)
    (h : Real.log D < A + headSum L X w Y - tailSum L X w Y) :
    NumericGap L X w A Y :=
  numericGap_of_nonneg hw ((log_abs_discr_le hD).trans_lt h)

/-- Certificate-shaped form: a lower bound `Hlo ≤ head`, an upper bound `tail ≤ Thi` and the
margin inequality `log D < A + Hlo − Thi` give `NumericGap`. -/
theorem numericGap_of_certificate {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ} {Y D : ℕ} {Hlo Thi : ℝ}
    (hw : ∀ q j, 0 ≤ w q j) (hD : (discr L).natAbs ≤ D)
    (hhead : Hlo ≤ headSum L X w Y) (htail : tailSum L X w Y ≤ Thi)
    (h : Real.log D < A + Hlo - Thi) :
    NumericGap L X w A Y :=
  numericGap_of_discr_le hw hD (by linarith)

end General

/-! ### The degree-25 field -/

/-- The numerical inequality left to the certified numerics: with the bound
`|D_L| ≤ 2²⁰ · 5²⁵ · 11²⁰` and cutoff `Y = 70000`,
`log (2²⁰ · 5²⁵ · 11²⁰) < A + head − tail`. -/
def ElevenNumeric (X : ℕ) (w : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  Real.log ((2 ^ 20 * 5 ^ 25 * 11 ^ 20 : ℕ) : ℝ) <
    A + headSum ElevenSelmerField X w 70000 - tailSum ElevenSelmerField X w 70000

theorem eleven_numericGap {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ} (hw : ∀ q j, 0 ≤ w q j)
    (num : ElevenNumeric X w A) : NumericGap ElevenSelmerField X w A 70000 :=
  numericGap_of_discr_le hw elevenSelmerField_discr_le num

theorem eleven_detectsSigns_of_weil {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ}
    (hw : ∀ q j, 0 ≤ w q j) (weil : WeilInequality ElevenSelmerField X w A)
    (num : ElevenNumeric X w A) : DetectsSigns ElevenSelmerField 70000 :=
  detectsSigns_of_weil weil (eleven_numericGap hw num)

/-- **Residual case from the analytic inequality.** The inputs are: the analytic hypothesis
`weil`, the numerical inequality `num` for a nonnegative weight, and the principality of the
primes of norm `≤ 70000`. -/
theorem eleven_residual_of_weil {X : ℕ} {w : ℕ → ℕ → ℝ} {A : ℝ}
    (hw : ∀ q j, 0 ≤ w q j) (weil : WeilInequality ElevenSelmerField X w A)
    (num : ElevenNumeric X w A)
    (small : ∀ v : HeightOneSpectrum (𝓞 ElevenSelmerField), v.asIdeal.absNorm ≤ 70000 →
      Submodule.IsPrincipal v.asIdeal)
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  eleven_residual_of_bounded_primes (eleven_detectsSigns_of_weil hw weil num) small a b c h h10

end Proofs.Beal.ElevenWeilInterface

#print axioms Proofs.Beal.ElevenWeilInterface.detectsSigns_of_weil
#print axioms Proofs.Beal.ElevenWeilInterface.numericGap_of_certificate
#print axioms Proofs.Beal.ElevenWeilInterface.eleven_residual_of_weil
