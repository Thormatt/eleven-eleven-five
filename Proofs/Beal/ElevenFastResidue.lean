module

public import Proofs.Beal.ElevenResidueCertificate

/-! A list-coefficient checker with the same result as the original checker. -/

@[expose] public section
namespace BealVerifierBenchmark

open Proofs.Beal.ElevenResultantCertificate
open Proofs.Beal.ElevenResidueCertificate

/-- Add a scalar multiple in one pass, preserving the original padding. -/
def scaleAdd (k : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => (k*x) :: xs.map (k*·)
  | x :: xs, y :: ys => (k*x+y) :: scaleAdd k xs ys

private theorem scaleAdd_eq (k : ℤ) (xs ys : List ℤ) :
    scaleAdd k xs ys = add (xs.map (k*·)) ys := by
  induction xs generalizing ys with
  | nil => simp [scaleAdd,add]
  | cons a as ih =>
    cases ys <;> simp [scaleAdd,add,ih,Function.comp_def]

private theorem add_zeros (xs ys : List ℤ) (h : xs.length≤ys.length) :
    add (xs.map ((0:ℤ)*·)) ys = ys := by
  rw [←scaleAdd_eq]
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simpa [scaleAdd] using ih bs (by simpa using h)

private theorem covers (c : ℤ) (cs bs : List ℤ) :
    bs.length ≤ (shift (multiply (c::cs) bs)).length := by
  have bound (xs ys : List ℤ) : xs.length ≤ (scaleAdd c xs ys).length := by
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      cases ys with
      | nil => simp [scaleAdd]
      | cons y ys => simpa [scaleAdd] using ih ys
  have hl := bound bs (shift (multiply cs bs))
  rw [scaleAdd_eq] at hl
  change bs.length ≤ (multiply (c::cs) bs).length at hl
  generalize multiply (c::cs) bs = zs at *
  cases zs with
  | nil => simpa [shift] using hl
  | cons a as => simp only [shift,List.length_cons] at *; omega

/-- In a non-final row the shifted tail already covers the second operand.
A zero coefficient can skip that row without shortening the result. -/
def fastMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | [k], ys => ys.map (k*·)
  | k :: j :: ks, ys =>
    let tail := shift (fastMul (j::ks) ys)
    if k=0 then tail else scaleAdd k ys tail

theorem fastMul_eq (xs ys : List ℤ) : fastMul xs ys = multiply xs ys := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => simp [fastMul,multiply,shift,add,Function.comp_def]
    | cons j js =>
      rw [fastMul,ih]
      split
      · next h => subst k; exact (add_zeros _ _ (covers _ _ _)).symm
      · exact scaleAdd_eq _ _ _

def fastRun (p : ℕ) (F : List ℤ) (e : ℕ) (r : List ℤ) : List PowerRow → Option (ℕ × List ℤ)
  | [] => some (e,r)
  | s::ss =>
    let square := fastMul r r
    if agree p (if s.bit then 0::square else square) (add (fastMul s.quotient F) s.remainder)
    then fastRun p F (exponentStep s.bit e) s.remainder ss else none

theorem fastRun_eq (p : ℕ) (F : List ℤ) (e : ℕ) (r : List ℤ) (ss : List PowerRow) :
    fastRun p F e r ss=run p F e r ss := by
  induction ss generalizing e r with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : agree p (squareStep s.bit r) (add (multiply s.quotient F) s.remainder)=true
    all_goals simp only [squareStep] at h; simp [fastRun,run,squareStep,fastMul_eq,ih,h]

def fastProduct : List (List ℤ) → List ℤ
  | [] => [1]
  | w::ws => fastMul w (fastProduct ws)

private theorem fastProduct_eq (ws : List (List ℤ)) : fastProduct ws=product ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [fastProduct,ih,fastMul_eq,product]

def fastVerify (p q : ℕ) (F : List ℤ) (ws : List (List ℤ)) (c : Certificate) : Bool :=
  match fastRun p F 0 [1] c.powers with
  | none => false
  | some (e,r) => decide (e=q) && agree p (fastProduct ws)
      (add (fastMul c.bezoutF F) (fastMul c.bezoutR (difference r [0,1])))

/-- The alternative returns the same boolean on every input, including rejected data. -/
theorem fastVerify_eq (p q : ℕ) (F : List ℤ) (ws : List (List ℤ)) (c : Certificate) :
    fastVerify p q F ws c=Proofs.Beal.ElevenResidueCertificate.verify p q F ws c := by
  cases h : run p F 0 [1] c.powers with
  | none => simp [fastVerify,Proofs.Beal.ElevenResidueCertificate.verify,fastRun_eq,h]
  | some pair =>
    obtain ⟨e,r⟩ := pair
    simp [fastVerify,Proofs.Beal.ElevenResidueCertificate.verify,fastRun_eq,h,fastProduct_eq,fastMul_eq]

theorem verified_of_fast (p q : ℕ) (F : List ℤ) (ws : List (List ℤ)) (c : Certificate)
    (h : fastVerify p q F ws c=true) : Proofs.Beal.ElevenResidueCertificate.verify p q F ws c=true := by
  rw [←fastVerify_eq]
  exact h

end BealVerifierBenchmark
