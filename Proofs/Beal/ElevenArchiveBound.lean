module

public import Proofs.Beal.ElevenClassCharacterTest
public import Proofs.Beal.ElevenPrimeBatch100
import Proofs.Beal.ElevenArchiveBatches.Range1000
import Proofs.Beal.ElevenArchiveBatches.Range2000
import Proofs.Beal.ElevenArchiveBatches.Range3000
import Proofs.Beal.ElevenArchiveBatches.Range4000
import Proofs.Beal.ElevenArchiveBatches.Range5000
import Proofs.Beal.ElevenArchiveBatches.Range6000
import Proofs.Beal.ElevenArchiveBatches.Range7000
import Proofs.Beal.ElevenArchiveBatches.Range8000
import Proofs.Beal.ElevenArchiveBatches.Range9000
import Proofs.Beal.ElevenArchiveBatches.Range10000
import Proofs.Beal.ElevenArchiveBatches.Range11000
import Proofs.Beal.ElevenArchiveBatches.Range12000
import Proofs.Beal.ElevenArchiveBatches.Range13000
import Proofs.Beal.ElevenArchiveBatches.Range14000
import Proofs.Beal.ElevenArchiveBatches.Range15000
import Proofs.Beal.ElevenArchiveBatches.Range16000
import Proofs.Beal.ElevenArchiveBatches.Range17000
import Proofs.Beal.ElevenArchiveBatches.Range18000
import Proofs.Beal.ElevenArchiveBatches.Range19000
import Proofs.Beal.ElevenArchiveBatches.Range20000
import Proofs.Beal.ElevenArchiveBatches.Range21000
import Proofs.Beal.ElevenArchiveBatches.Range22000
import Proofs.Beal.ElevenArchiveBatches.Range23000
import Proofs.Beal.ElevenArchiveBatches.Range24000
import Proofs.Beal.ElevenArchiveBatches.Range25000
import Proofs.Beal.ElevenArchiveBatches.Range26000
import Proofs.Beal.ElevenArchiveBatches.Range27000
import Proofs.Beal.ElevenArchiveBatches.Range28000
import Proofs.Beal.ElevenArchiveBatches.Range29000
import Proofs.Beal.ElevenArchiveBatches.Range30000
import Proofs.Beal.ElevenArchiveBatches.Range31000
import Proofs.Beal.ElevenArchiveBatches.Range32000
import Proofs.Beal.ElevenArchiveBatches.Range33000
import Proofs.Beal.ElevenArchiveBatches.Range34000
import Proofs.Beal.ElevenArchiveBatches.Range35000
import Proofs.Beal.ElevenArchiveBatches.Range36000
import Proofs.Beal.ElevenArchiveBatches.Range37000
import Proofs.Beal.ElevenArchiveBatches.Range38000
import Proofs.Beal.ElevenArchiveBatches.Range39000
import Proofs.Beal.ElevenArchiveBatches.Range40000
import Proofs.Beal.ElevenArchiveBatches.Range41000
import Proofs.Beal.ElevenArchiveBatches.Range42000
import Proofs.Beal.ElevenArchiveBatches.Range43000
import Proofs.Beal.ElevenArchiveBatches.Range44000
import Proofs.Beal.ElevenArchiveBatches.Range45000
import Proofs.Beal.ElevenArchiveBatches.Range46000
import Proofs.Beal.ElevenArchiveBatches.Range47000
import Proofs.Beal.ElevenArchiveBatches.Range48000
import Proofs.Beal.ElevenArchiveBatches.Range49000
import Proofs.Beal.ElevenArchiveBatches.Range50000
import Proofs.Beal.ElevenArchiveBatches.Range51000
import Proofs.Beal.ElevenArchiveBatches.Range52000
import Proofs.Beal.ElevenArchiveBatches.Range53000
import Proofs.Beal.ElevenArchiveBatches.Range54000
import Proofs.Beal.ElevenArchiveBatches.Range55000
import Proofs.Beal.ElevenArchiveBatches.Range56000
import Proofs.Beal.ElevenArchiveBatches.Range57000
import Proofs.Beal.ElevenArchiveBatches.Range58000
import Proofs.Beal.ElevenArchiveBatches.Range59000
import Proofs.Beal.ElevenArchiveBatches.Range60000
import Proofs.Beal.ElevenArchiveBatches.Range61000
import Proofs.Beal.ElevenArchiveBatches.Range62000
import Proofs.Beal.ElevenArchiveBatches.Range63000
import Proofs.Beal.ElevenArchiveBatches.Range64000
import Proofs.Beal.ElevenArchiveBatches.Range65000
import Proofs.Beal.ElevenArchiveBatches.Range66000
import Proofs.Beal.ElevenArchiveBatches.Range67000
import Proofs.Beal.ElevenArchiveBatches.Range68000
import Proofs.Beal.ElevenArchiveBatches.Range69000
import Proofs.Beal.ElevenArchiveBatches.Range70000

/-! # Principality of all prime ideals of norm at most 70,000

The first certificate covers rational primes up to 100. The subsequent
intervals cover 101 through 70,000. Every prime ideal in the norm range
lies above a rational prime in one of these intervals.
-/

@[expose] public section

namespace Proofs.Beal.ElevenArchiveBound

open IsDedekindDomain NumberField ElevenClassCharacterTest ElevenArchiveBatches
open scoped NumberField

local notation "O" => 𝓞 ElevenSelmerField

private def Covers (lo hi : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], lo ≤ p → p ≤ hi → ∀ P : Ideal O,
    P ∈ (Ideal.span {(p : ℤ)}).primesOver O → P.absNorm ≤ 70000 → Submodule.IsPrincipal P

private theorem Covers.append {lo mid hi : ℕ} (left : Covers lo mid)
    (right : Covers (mid + 1) hi) : Covers lo hi := by
  intro p hp hlo hhi
  by_cases hm : p ≤ mid
  · exact left p hlo hm
  · exact right p (by omega) hhi

private theorem checked_primes : Covers 0 70000 := by
  have first : Covers 0 100 := fun p _ _ hp => ElevenPrimeBatch100.principal_of_prime_le_100 p hp
  exact first
    |>.append Range1000.principal |>.append Range2000.principal |>.append Range3000.principal
    |>.append Range4000.principal |>.append Range5000.principal |>.append Range6000.principal
    |>.append Range7000.principal |>.append Range8000.principal |>.append Range9000.principal
    |>.append Range10000.principal |>.append Range11000.principal |>.append Range12000.principal
    |>.append Range13000.principal |>.append Range14000.principal |>.append Range15000.principal
    |>.append Range16000.principal |>.append Range17000.principal |>.append Range18000.principal
    |>.append Range19000.principal |>.append Range20000.principal |>.append Range21000.principal
    |>.append Range22000.principal |>.append Range23000.principal |>.append Range24000.principal
    |>.append Range25000.principal |>.append Range26000.principal |>.append Range27000.principal
    |>.append Range28000.principal |>.append Range29000.principal |>.append Range30000.principal
    |>.append Range31000.principal |>.append Range32000.principal |>.append Range33000.principal
    |>.append Range34000.principal |>.append Range35000.principal |>.append Range36000.principal
    |>.append Range37000.principal |>.append Range38000.principal |>.append Range39000.principal
    |>.append Range40000.principal |>.append Range41000.principal |>.append Range42000.principal
    |>.append Range43000.principal |>.append Range44000.principal |>.append Range45000.principal
    |>.append Range46000.principal |>.append Range47000.principal |>.append Range48000.principal
    |>.append Range49000.principal |>.append Range50000.principal |>.append Range51000.principal
    |>.append Range52000.principal |>.append Range53000.principal |>.append Range54000.principal
    |>.append Range55000.principal |>.append Range56000.principal |>.append Range57000.principal
    |>.append Range58000.principal |>.append Range59000.principal |>.append Range60000.principal
    |>.append Range61000.principal |>.append Range62000.principal |>.append Range63000.principal
    |>.append Range64000.principal |>.append Range65000.principal |>.append Range66000.principal
    |>.append Range67000.principal |>.append Range68000.principal |>.append Range69000.principal
    |>.append Range70000.principal

/-- Every prime ideal in the degree-25 field of absolute norm at most 70,000 is principal. -/
theorem bounded_prime_principal (v : HeightOneSpectrum O) (hv : v.asIdeal.absNorm ≤ 70000) :
    Submodule.IsPrincipal v.asIdeal := by
  apply ElevenBoundedPrimeFamily.principal_of_prime_families _ v hv
  intro p hp hb
  let : Fact p.Prime := ⟨hp⟩
  exact checked_primes p (Nat.zero_le _) hb

/-- Detection of sign characters in this norm range gives odd class number. -/
theorem classNumber_odd_of_detectsSigns (det : DetectsSigns ElevenSelmerField 70000) :
    Odd (classNumber ElevenSelmerField) :=
  classNumber_odd_of_principal det bounded_prime_principal

/-- The signed residual implication with the analytic detection statement as its only
field-theoretic hypothesis. -/
theorem eleven_residual_of_detectsSigns (det : DetectsSigns ElevenSelmerField 70000)
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  eleven_residual_of_bounded_primes det bounded_prime_principal a b c h h10

end Proofs.Beal.ElevenArchiveBound
