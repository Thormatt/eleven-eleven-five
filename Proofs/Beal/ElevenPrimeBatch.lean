module

public import Proofs.Beal.ElevenBoundedPrimeFamily

/-! # Bounded-prime certificates in batches

For a fixed rational prime the entries have consecutive residue degrees, starting
at one. The next prime power must exceed the cutoff. Each entry may refer to an
already-defined list of norm witnesses shared with other residue degrees.
-/

@[expose] public section

namespace Proofs.Beal.ElevenPrimeBatch

open NumberField ElevenArchiveFamily ElevenBoundedPrimeFamily
open scoped NumberField

local notation "O" => 𝓞 ElevenSelmerField

structure Group where
  ws : List Witness
  cert : ElevenResidueCertificate.Certificate

structure PrimeRecord where
  p : ℕ
  groups : List Group

/-- Test degrees 1 through the length of the list and the first omitted prime power. -/
def checkRecord (bound : ℕ) (r : PrimeRecord) : Bool :=
  decide (bound < r.p ^ (r.groups.length + 1)) &&
    (List.finRange r.groups.length).all (fun i =>
      let g := r.groups[i.val]
      checkGroup r.p (r.p ^ (i.val + 1)) g.ws g.cert)

def checkBatch (bound : ℕ) (rs : List PrimeRecord) : Bool :=
  rs.all (checkRecord bound)

/-- Every prime ideal under the cutoff above the recorded prime is principal. -/
theorem checkRecord_principal {bound : ℕ} {r : PrimeRecord} [Fact r.p.Prime]
    (h : checkRecord bound r = true)
    (P : Ideal O) (hP : P ∈ (Ideal.span {(r.p : ℤ)}).primesOver O)
    (hbound : P.absNorm ≤ bound) : Submodule.IsPrincipal P := by
  obtain ⟨hcut, hall⟩ := Bool.and_eq_true_iff.mp h
  let group (e : ℕ) := r.groups[e - 1]?.getD ⟨[], ⟨[], [], []⟩⟩
  apply prime_principal_of_checks r.p bound r.groups.length (fun e => (group e).ws)
    (fun e => (group e).cert) (of_decide_eq_true hcut) _ P hP hbound
  intro e hpos hle
  have hi : e - 1 < r.groups.length := by omega
  let i : Fin r.groups.length := ⟨e - 1, hi⟩
  have hok := List.all_eq_true.mp hall i (List.mem_finRange i)
  simpa only [group, i, List.getElem?_eq_getElem hi, Option.getD_some,
    Nat.sub_add_cancel hpos] using hok

/-- A verified batch covers every bounded prime ideal over a listed rational prime. -/
theorem checkBatch_principal {bound : ℕ} {rs : List PrimeRecord} (h : checkBatch bound rs = true)
    (p : ℕ) [Fact p.Prime] (hmem : p ∈ rs.map PrimeRecord.p)
    (P : Ideal O) (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver O)
    (hbound : P.absNorm ≤ bound) : Submodule.IsPrincipal P := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
  exact checkRecord_principal (List.all_eq_true.mp h r hr) P hP hbound

end Proofs.Beal.ElevenPrimeBatch
