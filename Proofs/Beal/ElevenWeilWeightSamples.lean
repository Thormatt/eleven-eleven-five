module

public import Proofs.Beal.ElevenWeilWeightBounds

/-! # Verified B15 scalar-weight endpoints -/

@[expose] public section
namespace Proofs.Beal.ElevenWeilWeightSamples

open ElevenWeilWeightBounds

set_option Elab.async false

theorem bounds_150000 :
    (((1231868873967/20000000000000000) : ℚ) : ℝ) ≤ scalarWeight 150000 ∧
      scalarWeight 150000 ≤ (((61593444117297/1000000000000000000) : ℚ) : ℝ) :=
  Endpoint.sound (n := 150000) (lo := (1231868873967/20000000000000000)) (hi := (61593444117297/1000000000000000000))
    (r := ⟨17, (1489798821/125000000), (5959195289/500000000), (150978743/50000000)⟩) (by decide +kernel)

theorem bounds_4000000 :
    (((858053563583/1000000000000000000) : ℚ) : ℝ) ≤ scalarWeight 4000000 ∧
      scalarWeight 4000000 ≤ (((858053611379/1000000000000000000) : ℚ) : ℝ) :=
  Endpoint.sound (n := 4000000) (lo := (858053563583/1000000000000000000)) (hi := (858053611379/1000000000000000000))
    (r := ⟨21, (15201804913/1000000000), (1520180493/100000000), (385144183/100000000)⟩) (by decide +kernel)

end Proofs.Beal.ElevenWeilWeightSamples
