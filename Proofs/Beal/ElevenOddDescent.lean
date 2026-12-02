module

public import Proofs.Beal.ElevenLogCharacters
public import Proofs.Beal.ElevenOddKummerSpan

/-! # Residual descent with odd class number -/

@[expose] public section

namespace Proofs.Beal.ElevenOddDescent

open NumberField ElevenSelmerUnits ElevenCurveLocalization ElevenCharacterTable
  ElevenDyadicMatrix ElevenGeometricDescent ElevenLogCharacters ElevenOddKummerSpan

/-- The global part of the residual descent needs only odd class number.
The two local sample classes and the identification of logarithms with the disk integrals
are the geometric hypotheses. The column equations compare the local characters with the certificate. -/
theorem eleven_residual_of_odd_class_number
    {χ : SquareClass LocalBranchField →* Multiplicative (Fin 27 → ZMod 2)}
    (H : LocalLogSamples χ) (hlog : IdentifiesDiskIntegrals H.p H.q)
    (hcols : ∀ j, (restrictedCharacters χ (classRepresentative j)).toAdd = fun i ↦ localization i j)
    (hodd : Odd (classNumber ElevenSelmerField))
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  eleven_residual_of_geometric_descent_of_span χ hcols (classRepresentatives_span_of_odd hodd)
    (H.disk_conditions hlog) a b c h h10

end Proofs.Beal.ElevenOddDescent
