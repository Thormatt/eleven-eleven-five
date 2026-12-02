module

public import Proofs.Beal.ElevenTailExact

/-! # Chaining consecutive tail windows (B83)

`Chain X w χ a c S` says that `(a, c]` is cut into consecutive windows `(aᵢ, aᵢ₊₁]` with
`-sliceSum X w aᵢ aᵢ₊₁ χ ≤ Tᵢ` and `S = Σ Tᵢ` (as `T₀ + (T₁ + (… + 0))`). Repeated use of
`signedTail_eq_slice_add` turns a chain and a bound `R` above `c` into a bound `S + R` above `a`
(`neg_signedTail_le_of_chain`). Generated instantiations build the chain term with `Chain.cons`,
so each window's bound `Tᵢ` is read off the window theorem by unification, and the rational
total is checked once at the end (`neg_signedTail_le_of_chain_le`).
-/

@[expose] public section

namespace Proofs.Beal.ElevenTailChain

open NumberField ElevenSignedTail ElevenTailExact
open scoped NumberField

variable {L : Type*} [Field L] [NumberField L] (X : ℕ) (w : ℕ → ℕ → ℝ)
  (χ : ClassGroup (𝓞 L) →* ℤˣ)

/-- Consecutive windows from `a` to `c` with rational slice bounds summing to `S`. -/
inductive Chain : ℕ → ℕ → ℚ → Prop
  | nil (a : ℕ) : Chain a a 0
  | cons {a b c : ℕ} {T S : ℚ} (hab : a ≤ b) (hT : -sliceSum X w a b χ ≤ (T : ℝ))
      (rest : Chain b c S) : Chain a c (T + S)

/-- **Chaining.** A chain of window bounds from `a` to `c` and a bound `R` above `c` give the
bound `S + R` above `a`. -/
theorem neg_signedTail_le_of_chain {a c : ℕ} {S : ℚ} (h : Chain X w χ a c S) {R : ℝ}
    (hR : -signedTail X w c χ ≤ R) : -signedTail X w a χ ≤ (S : ℝ) + R := by
  induction h with
  | nil a => simpa using hR
  | cons hab hT rest ih =>
    have := neg_signedTail_le_of_slice hab w χ hT (ih hR)
    push_cast
    linarith

/-- The same with the total replaced by any rational upper bound `N` (closed by
`decide +kernel` or `norm_num` in instantiations). -/
theorem neg_signedTail_le_of_chain_le {a c : ℕ} {S : ℚ} (h : Chain X w χ a c S) {N : ℚ}
    (hS : S ≤ N) {R : ℝ} (hR : -signedTail X w c χ ≤ R) :
    -signedTail X w a χ ≤ (N : ℝ) + R := by
  have := neg_signedTail_le_of_chain X w χ h hR
  have hS' : (S : ℝ) ≤ N := by exact_mod_cast hS
  linarith

/-- Concatenation of chains. -/
theorem Chain.trans {a b c : ℕ} {S S' : ℚ} (h : Chain X w χ a b S) (h' : Chain X w χ b c S') :
    Chain X w χ a c (S + S') := by
  induction h with
  | nil a => simpa using h'
  | cons hab hT rest ih =>
    rw [add_assoc]
    exact .cons hab hT (ih h')

end Proofs.Beal.ElevenTailChain
