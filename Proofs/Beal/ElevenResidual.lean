module

public import Proofs.Beal.ElevenWeilProved
public import Proofs.Beal.ElevenB15GapFinal
public import Proofs.Beal.ElevenPrimeExtension

/-! # The signed primitive residual case of the (11,11,5) equation -/

@[expose] public section

namespace Proofs.Beal.ElevenResidual

/-- Detection through norm 150,000 and principality up to that norm force the ordinary class number to be odd. -/
theorem classNumber_odd : Odd (NumberField.classNumber ElevenSelmerField) :=
  ElevenPrimeExtension.classNumber_odd_of_detectsSigns
    (ElevenSplitPrimeSigns.detectsSigns_of_characterGap
      ElevenWeilProved.b15_weil ElevenB15Gap.characterGap)

/-- The residual divisibility condition for a signed primitive solution. -/
theorem eleven_residual
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  ElevenChartResidual.eleven_residual_of_odd classNumber_odd a b c h h10

end Proofs.Beal.ElevenResidual
