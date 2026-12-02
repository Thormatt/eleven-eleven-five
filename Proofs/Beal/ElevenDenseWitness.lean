module

public import Proofs.Beal.ElevenResultantCertificate

/-! # The B12 norm numerator above 3

The second archive record uses a denominator of 16 and the variable x = −b.
The coefficient lists below use b. The 24 pseudo-division steps store the two
scalars and the quotient. Each remainder is recovered coefficientwise and
then checked against the original pseudo-division identity.
-/

@[expose] public section

namespace Proofs.Beal.ElevenDenseWitness

open Polynomial ElevenResultantCertificate

def minpolyCoeffs : List ℤ := [32, 0, 0, 0, 0, 16, 0, 0, 0, 0, -32, 0, 0, 0, 0, -12, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1]
def numeratorCoeffs : List ℤ := [112, 64, -144, 16, 112, -40, -32, 72, 8, -32, -76, -36, 100, 0, -56, 18, 10, -30, 0, 14, 4, 2, -6, 0, 3]

private def steps : List (ℤ × ℤ × List ℤ) := [
  (3, 2, [0, 1]),
  (3, -1, [1, 3]),
  (121, 3, [-5, 33]),
  (676, 363, [-393, 286]),
  (121, 676, [-621, 286]),
  (384, 121, [373, 88]),
  (27, 32, [-119, 72]),
  (722, -27, [365, 342]),
  (946729, 17328, [89, 36974]),
  (52722121, -3786916, [765414, 7064953]),
  (4963984, -52722121, [1561676, 4044377]),
  (349281, 310249, [4030576, 5266992]),
  (1678295089, -5588496, [-41310724, 24211497]),
  (78705497025, 1678295089, [-4096227182, 11493087015]),
  (2598682633849, -314821988100, [140895822773, 452250603435]),
  (1243034730125, 2598682633849, [-386680533286, 803772700015]),
  (2041594707, -9944277841, [-3133351399, 13007108635]),
  (1968230988, 85066446125, [65988269441, 10022886270]),
  (8094615419, 3936461976, [-9722257151, 2084492934]),
  (373571584, 6622867161, [-6582067129, 5767417216]),
  (38858403, 8218574848, [-54179069, 69561472]),
  (361, 12952801, [70359, 205143]),
  (25, -1083, [74, 95]),
  (49, -25, [8, 35])
]

private def rows (a b : List ℤ) : List (ℤ × ℤ × List ℤ) → List Row
  | [] => []
  | (d, c, q) :: tail =>
    let difference := List.zipWithAll (fun x y => x.getD 0 - y.getD 0)
      (a.map (d * ·)) (multiply q b)
    let r := ((difference.map (· / c)).reverse.dropWhile (· == 0)).reverse
    ⟨d, c, q, r⟩ :: rows b r tail

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- The signed resultant of the dense numerator is 3⁵ times the 25th power
of the common denominator of the archived element. -/
theorem resultant_eq : resultant (ofCoeffList minpolyCoeffs) (ofCoeffList numeratorCoeffs) =
    (3 : ℤ) ^ 5 * 16 ^ 25 := by
  apply verify_sound (rows := rows minpolyCoeffs numeratorCoeffs steps)
  decide +kernel

end Proofs.Beal.ElevenDenseWitness
