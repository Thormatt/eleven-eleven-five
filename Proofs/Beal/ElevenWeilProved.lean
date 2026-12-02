module

public import Proofs.Beal.ElevenWeilRightAssembly
public import Proofs.Beal.ElevenWeilHorizontalDecay

/-! # The signed Weil inequality for the degree-25 descent field -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilProved

open ElevenWeilAutocorrelation ElevenWeilArchimedean ElevenWeilPrimeWeight ElevenWeilInterface
open ElevenWeilContourLimit ElevenWeilHorizontalDecay ElevenWeilRightAssembly

/-- The compact B15 test gives the signed inequality for every nontrivial ordinary
class character. The zero contribution is nonnegative throughout the critical strip. -/
theorem b15_weil : WeilInequality ElevenSelmerField 58952625459 (primeWeight b15Width)
    (archTerm b15Width) := by
  intro χ hχ
  obtain ⟨p⟩ := character_pair ElevenSelmerField χ hχ
  have h := right_nonnegative ElevenSelmerField χ hχ p.lower_tendsto p.upper_tendsto
    p.ordered p.lower_zero_free p.upper_zero_free (right_integrable χ hχ)
    p.lower_integral p.upper_integral
  rw [twice_right_value χ hχ, Complex.ofReal_re] at h
  linarith

end Proofs.Beal.ElevenWeilProved
