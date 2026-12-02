module

public import Proofs.Beal.ElevenB15Gap
public import Proofs.Beal.ElevenHeadTagRecords
public import Proofs.Beal.ElevenHeadBinData
public import Proofs.Beal.ElevenTailChainData

/-! # The B15 character gap at `Y = 150000`, unconditionally (B83)

Discharges the two hypotheses of `ElevenB15Gap.characterGap_of_parts`:

* the head bound, from `ElevenHeadBinData.head_le` and the tag records of
  `ElevenHeadTagRecords` (13 shards; `ElevenHeadTags` holds the same records)
  (linked by `countsRec_eq`, a kernel-checked list equality), and
* the near-tail bound, `ElevenTailChain.near_le` (385 window theorems chained).

This file needs the oleans of `ElevenHeadTagRecords`, `ElevenHeadBinData`, `ElevenTailChainData` and
all twenty `ElevenTailWindows.W*` modules.
-/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000

namespace Proofs.Beal.ElevenB15Gap

open NumberField ElevenHeadSum ElevenWeilPrimeWeight ElevenWeilAutocorrelation ElevenWeilArchimedean
open scoped NumberField

/-- The head counts of `ElevenHeadBinData` are exactly the tag records' counts. -/
theorem countsRec_eq :
    ElevenHeadTagRecords.records.map (fun r => (r.1, r.2.length)) = ElevenHeadBinData.countsRec := by
  decide +kernel

theorem countsRec_certified :
    ∀ c ∈ ElevenHeadBinData.countsRec, c.1 ≤ 150000 ∧ HasPrimes ElevenSelmerField c.1 c.2 := by
  intro c hc
  rw [← countsRec_eq] at hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact ⟨(ElevenHeadTagRecords.records_le r hr).trans (by norm_num),
    ElevenHeadTagRecords.records_hasPrimes r hr⟩

/-- **B84's character gap for the B15 test at `Y = 150000`.** -/
theorem characterGap :
    ElevenSplitPrimeSigns.CharacterGap ElevenSelmerField 58952625459
      (primeWeight b15Width) (archTerm b15Width) 150000 :=
  characterGap_of_parts (ElevenHeadBinData.head_le countsRec_certified)
    ElevenTailChain.near_le

end Proofs.Beal.ElevenB15Gap
