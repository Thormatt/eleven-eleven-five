module

public import Proofs.Beal.ElevenWitnessCoverage
public import Proofs.Beal.ElevenResultantCertificate

/-! # Residue-polynomial coverage certificates

The verifier reads the bits of the residue cardinality from left to right.
Each supplied square-and-multiply remainder is checked coefficientwise modulo
the rational prime. A final Bézout identity certifies divisibility of the
full product of witness numerators by the required gcd.
-/

@[expose] public section

namespace Proofs.Beal.ElevenResidueCertificate

open Polynomial ElevenWitnessCoverage
open ElevenResultantCertificate (add multiply shift)

structure PowerRow where
  bit : Bool
  quotient : List ℤ
  remainder : List ℤ
deriving Repr

structure Certificate where
  powers : List PowerRow
  bezoutF : List ℤ
  bezoutR : List ℤ
deriving Repr

def difference (a b : List ℤ) : List ℤ := add a (b.map ((-1 : ℤ) * ·))

def agree (p : ℕ) (a b : List ℤ) : Bool :=
  (difference a b).all (fun z => decide ((z : ZMod p) = 0))

def squareStep (bit : Bool) (r : List ℤ) : List ℤ :=
  if bit then 0 :: multiply r r else multiply r r

def exponentStep (bit : Bool) (e : ℕ) : ℕ := (e + e) + (if bit then 1 else 0)

def run (p : ℕ) (F : List ℤ) (e : ℕ) (r : List ℤ) : List PowerRow → Option (ℕ × List ℤ)
  | [] => some (e, r)
  | s :: ss =>
    if agree p (squareStep s.bit r) (add (multiply s.quotient F) s.remainder) then
      run p F (exponentStep s.bit e) s.remainder ss
    else none

def product : List (List ℤ) → List ℤ
  | [] => [1]
  | w :: ws => multiply w (product ws)

def verify (p q : ℕ) (F : List ℤ) (witnesses : List (List ℤ)) (cert : Certificate) : Bool :=
  match run p F 0 [1] cert.powers with
  | none => false
  | some (e, r) => decide (e = q) && agree p (product witnesses)
      (add (multiply cert.bezoutF F) (multiply cert.bezoutR (difference r [0, 1])))

private noncomputable abbrev red (p : ℕ) (l : List ℤ) : (ZMod p)[X] :=
  modPrime p (ofCoeffList l)

private theorem red_add (p : ℕ) (l r : List ℤ) : red p (add l r) = red p l + red p r := by
  simp [red, modPrime, add]

private theorem red_difference (p : ℕ) (l r : List ℤ) :
    red p (difference l r) = red p l - red p r := by
  simp [difference, red_add, red, modPrime, sub_eq_add_neg]

private theorem red_multiply (p : ℕ) (l r : List ℤ) :
    red p (multiply l r) = red p l * red p r := by
  have hshift (w : List ℤ) : ofCoeffList (shift w) = X * ofCoeffList w := by
    cases w <;> simp [shift]
  have hmul : ofCoeffList (multiply l r) = ofCoeffList l * ofCoeffList r := by
    induction l with
    | nil => simp [multiply]
    | cons a as ih =>
      simp only [multiply, add, ofCoeffList_zipWithAll_add, ofCoeffList_map_mul,
        hshift, ih, ofCoeffList_cons]
      ring
  simp only [red, modPrime, hmul, Polynomial.map_mul]

private theorem red_product (p : ℕ) (ws : List (List ℤ)) :
    red p (product ws) = (ws.map (red p)).prod := by
  induction ws with
  | nil => simp [product, red, modPrime, ofCoeffList_cons]
  | cons w ws ih => simp [product, red_multiply, ih]

private theorem red_X (p : ℕ) : red p [0, 1] = X := by
  simp [red, modPrime, ofCoeffList_cons]

private theorem red_one (p : ℕ) : red p [1] = 1 := by
  simp [red, modPrime, ofCoeffList_cons]

private theorem agree_sound {p : ℕ} {a b : List ℤ} (h : agree p a b = true) :
    red p a = red p b := by
  have vanishes (l : List ℤ) (hz : l.all (fun z => decide ((z : ZMod p) = 0)) = true) :
      red p l = 0 := by
    induction l with
    | nil => simp [red, modPrime]
    | cons z zs ih =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hz
      have hz' : (z : ZMod p) = 0 := of_decide_eq_true h₁
      simp only [red, modPrime, ofCoeffList_cons, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, hz', map_zero, zero_add,
        ih h₂, mul_zero]
  exact sub_eq_zero.mp ((red_difference p a b).symm.trans (vanishes _ h))

private theorem run_sound {p : ℕ} {F : List ℤ} {E : Type*} [CommRing E]
    (π : (ZMod p)[X] →+* E) (hF : π (red p F) = 0) (ss : List PowerRow)
    {e k : ℕ} {r t : List ℤ} (hr : π (red p r) = π X ^ e)
    (h : run p F e r ss = some (k, t)) : π (red p t) = π X ^ k := by
  induction ss generalizing e r with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hr
  | cons s ss ih =>
    simp only [run] at h
    split at h
    · rename_i hrow
      apply ih _ h
      have hstep := congrArg π (agree_sound hrow)
      rw [red_add, red_multiply, map_add, map_mul, hF, mul_zero, zero_add] at hstep
      rw [← hstep]
      cases s.bit with
      | false => simp [squareStep, exponentStep, red_multiply, hr, pow_add]
      | true =>
        have hshift (w : List ℤ) : red p (0 :: w) = X * red p w := by
          simp [red, modPrime]
        simp [squareStep, exponentStep, hshift, red_multiply, hr, pow_add, mul_comm]
    · contradiction

/-- If the verifier accepts, the witness polynomials jointly cover every common
root of the field polynomial and the finite-field Frobenius polynomial. -/
theorem verify_sound {p q : ℕ} [Fact p.Prime] {F : List ℤ}
    {witnesses : List (List ℤ)} {cert : Certificate}
    (h : verify p q F witnesses cert = true) :
    GCDMonoid.gcd (modPrime p (ofCoeffList F)) (X ^ q - X) ∣
      (witnesses.map (fun w => modPrime p (ofCoeffList w))).prod := by
  let g := GCDMonoid.gcd (red p F) (X ^ q - X)
  let I : Ideal (ZMod p)[X] := Ideal.span {g}
  let π := Ideal.Quotient.mk I
  have hF : π (red p F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (gcd_dvd_left _ _))
  have hX : π X ^ q = π X := by
    apply sub_eq_zero.mp
    rw [← map_pow, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (gcd_dvd_right _ _))
  unfold verify at h
  split at h
  · contradiction
  · rename_i e r hrun
    obtain ⟨he, hbezout⟩ := Bool.and_eq_true_iff.mp h
    have hr := run_sound π hF cert.powers (by simp [red_one]) hrun
    rw [of_decide_eq_true he, hX] at hr
    have hz := congrArg π (agree_sound hbezout)
    rw [red_product, red_add, red_multiply, red_multiply, red_difference, red_X] at hz
    simp only [map_add, map_mul, map_sub, hF, hr, sub_self, mul_zero, add_zero] at hz
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

end Proofs.Beal.ElevenResidueCertificate
