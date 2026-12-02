module

public import Proofs.Beal.ElevenWeilArchimedean
public import Proofs.Beal.ElevenWeilFarWheelData

/-! # The B15 character gap at `Y = 150000` from its finite pieces (B83)

`characterGap_of_parts` assembles B84's `CharacterGap` for the B15 test at `Y = 150000` from

* the head lower bound `H = 1213121631021054547/50000000000000000 ≈ 24.2624326`
  (`ElevenHeadBinData.head_le`, from the greedy ratio-1.01 bins and the head tag records),
* the near-tail chain over `(150000, 4000000]` with total `N = 6883298377/5000000000 ≈ 1.3766597`
  (`ElevenTailChain.near_le`, from the 385 window theorems),
* B126's far bound `F = 991521525294578799/500000000000000000 ≈ 1.9830431` above `4000000`
  (`ElevenWeilFarWheelData.far_loss_le`), and
* B95's archimedean and discriminant constants (`characterGap_of_b15_bounds`).

The head and near-tail bounds are hypotheses here, stated literally as the conclusions of
`head_le` and `near_le`, so that `ElevenB15GapFinal` only has to supply them. The margin is
`81.343 + H - (N + F) - 102.057 ≈ 0.18873 > 0` (`margin`).
-/

@[expose] public section

namespace Proofs.Beal.ElevenB15Gap

open NumberField ElevenSignedTail ElevenWeilInterface ElevenWeilPrimeWeight ElevenWeilAutocorrelation
  ElevenWeilShape ElevenWeilArchimedean
open scoped NumberField

/-- The rational margin of the B15 test at `Y = 150000`. -/
theorem margin :
    (102.057 : ℝ) < 81.343 + ((1213121631021054547/50000000000000000 : ℚ) : ℝ) -
      (((6883298377/5000000000 : ℚ) : ℝ) + ((991521525294578799/500000000000000000) : ℝ)) := by
  norm_num

/-- The slack in `margin`, about `0.18873`. -/
theorem margin_slack :
    81.343 + ((1213121631021054547/50000000000000000 : ℚ) : ℝ) -
      (((6883298377/5000000000 : ℚ) : ℝ) + ((991521525294578799/500000000000000000) : ℝ)) -
      102.057 = 94364947215966671/500000000000000000 := by
  norm_num

/-- **The B15 character gap at `Y = 150000`**, from the head bound and the near-tail chain. -/
theorem characterGap_of_parts
    (head : ((1213121631021054547/50000000000000000 : ℚ) : ℝ) ≤
      headSum ElevenSelmerField 58952625459 (primeWeight b15Width) 150000)
    (near : ∀ (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) {R : ℝ},
      -signedTail 58952625459 (primeWeight b15Width) 4000000 χ ≤ R →
      -signedTail 58952625459 (primeWeight b15Width) 150000 χ ≤
        ((6883298377/5000000000 : ℚ) : ℝ) + R) :
    ElevenSplitPrimeSigns.CharacterGap ElevenSelmerField 58952625459
      (primeWeight b15Width) (archTerm b15Width) 150000 :=
  characterGap_of_b15_bounds head
    (fun χ _ _ => near χ (ElevenWeilFarWheelData.far_loss_le χ)) margin

end Proofs.Beal.ElevenB15Gap
