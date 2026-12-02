module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.CoeffList

/-! # Integer resultant certificates from pseudo-division

All coefficient lists start with the constant term. Each row supplies integers
`d,c`, a quotient `T` and a remainder `R` satisfying `d A = T B + c R`.
The next pair is `B,R`. A constant final divisor terminates the certificate.
-/

@[expose] public section

namespace Proofs.Beal.ElevenResultantCertificate

open Polynomial

/-- One fraction-free Euclidean step with explicit degree bounds. -/
theorem resultant_step {K : Type*} [CommRing K] (A B T R : K[X]) (d c : K)
    {m n r : ℕ} (hT : T.natDegree + n ≤ m) (hB : B.natDegree ≤ n)
    (hR : R.natDegree ≤ r) (hrm : r ≤ m) (hdiv : C d * A = T * B + C c * R) :
    d ^ n * resultant A B m n =
      (-1) ^ (m * n) * B.coeff n ^ (m - r) * c ^ n * resultant B R n r := by
  have hswap : C d * A = C c * R + B * T := by rw [hdiv]; ring
  calc
    _ = resultant (C d * A) B m n := (resultant_C_mul_left A B m n d).symm
    _ = (-1) ^ (m * n) * resultant B (C c * R + B * T) n m := by
      rw [resultant_comm (C d * A) B m n, hswap]
    _ = (-1) ^ (m * n) * (c ^ n * resultant B R n m) := by
      rw [resultant_add_mul_right _ _ _ _ _ hT hB, resultant_C_mul_right]
    _ = _ := by
      have hpad := resultant_add_right_deg B R n r (m - r) hR
      rw [Nat.add_sub_of_le hrm] at hpad
      rw [hpad]
      ring

/-- Using the true degrees, the quotient degree bound follows from pseudo-division. -/
theorem pseudoDivision_resultant (A B T R : ℤ[X]) (d c : ℤ)
    (hmn : B.natDegree ≤ A.natDegree) (hrn : R.natDegree < B.natDegree)
    (hdiv : C d * A = T * B + C c * R) :
    d ^ B.natDegree * resultant A B =
      (-1) ^ (A.natDegree * B.natDegree) * B.leadingCoeff ^ (A.natDegree - R.natDegree) *
        c ^ B.natDegree * resultant B R := by
  apply resultant_step _ _ _ _ _ _ _ le_rfl le_rfl (hrn.le.trans hmn) hdiv
  by_cases ht : T = 0
  · simpa [ht] using hmn
  have hb : B ≠ 0 := fun hb => by simp [hb] at hrn
  have htB : T * B = C d * A - C c * R := by rw [hdiv, add_sub_cancel_right]
  rw [← natDegree_mul ht hb, htB]
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _)
    ((natDegree_C_mul_le _ _).trans (hrn.le.trans hmn)))

/-- The terminating resultant for a constant second polynomial. -/
theorem resultant_constant {K : Type*} [CommRing K] (B : K[X]) (q : K) :
    resultant B (C q) = q ^ B.natDegree := by
  rw [natDegree_C, resultant_C_zero_right]

structure Row where
  d : ℤ
  c : ℤ
  quotient : List ℤ
  remainder : List ℤ
deriving Repr

def listDegree (l : List ℤ) : ℕ := l.length - 1

def add (a b : List ℤ) := List.zipWithAll (fun x y => x.getD 0 + y.getD 0) a b

def shift : List ℤ → List ℤ
  | [] => []
  | a :: as => 0 :: a :: as

def multiply : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => add (b.map (a * ·)) (shift (multiply as b))

private theorem ofCoeffList_shift (b : List ℤ) : ofCoeffList (shift b) = X * ofCoeffList b := by
  cases b <;> simp [shift]

private theorem ofCoeffList_multiply (a b : List ℤ) :
    ofCoeffList (multiply a b) = ofCoeffList a * ofCoeffList b := by
  induction a with
  | nil => simp [multiply]
  | cons a as ih =>
    simp only [multiply, add, ofCoeffList_zipWithAll_add, ofCoeffList_map_mul,
      ofCoeffList_shift, ih, ofCoeffList_cons]
    ring

private theorem degree_bound (l : List ℤ) : (ofCoeffList l).natDegree ≤ listDegree l := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  simp only [coeff_ofCoeffList, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by unfold listDegree at hk; omega)]
  rfl

private theorem degree_exact (l : List ℤ) (h : l.getD (listDegree l) 0 ≠ 0) :
    (ofCoeffList l).natDegree = listDegree l :=
  natDegree_eq_of_le_of_coeff_ne_zero (degree_bound l) (by simpa using h)

def stepConditions (a b : List ℤ) (s : Row) : Prop :=
  s.d ≠ 0 ∧ s.c ≠ 0 ∧ listDegree s.remainder < listDegree b ∧ listDegree b ≤ listDegree a ∧
    listDegree s.quotient + listDegree b ≤ listDegree a ∧
    a.map (s.d * ·) = add (multiply s.quotient b) (s.remainder.map (s.c * ·))

instance (a b : List ℤ) (s : Row) : Decidable (stepConditions a b s) := by
  unfold stepConditions
  infer_instance

def factor (a b : List ℤ) (s : Row) : ℤ :=
  (-1) ^ (listDegree a * listDegree b) * b.getD (listDegree b) 0 ^ (listDegree a - listDegree s.remainder) *
    s.c ^ listDegree b

private theorem row_sound {a b : List ℤ} {s : Row} (h : stepConditions a b s) :
    s.d ^ listDegree b * resultant (ofCoeffList a) (ofCoeffList b) (listDegree a) (listDegree b) =
      factor a b s * resultant (ofCoeffList b) (ofCoeffList s.remainder) (listDegree b) (listDegree s.remainder) := by
  obtain ⟨_, _, hr, hb, hq, heq⟩ := h
  have hpoly := congrArg (ofCoeffList (R := ℤ)) heq
  simp only [ofCoeffList_map_mul, add, ofCoeffList_zipWithAll_add, ofCoeffList_multiply] at hpoly
  simpa only [factor, coeff_ofCoeffList] using
    resultant_step _ _ _ _ _ _ ((Nat.add_le_add_right (degree_bound _) _).trans hq)
      (degree_bound _) (degree_bound _) (hr.le.trans hb) hpoly

def divideChecked (d x : ℤ) : Option ℤ :=
  if d ≠ 0 ∧ d * (x / d) = x then some (x / d) else none

def evaluate (a b : List ℤ) : List Row → Option ℤ
  | [] => if listDegree b = 0 then some (b.getD 0 0 ^ listDegree a) else none
  | s :: ss => if stepConditions a b s then
      (evaluate b s.remainder ss).bind (fun t => divideChecked (s.d ^ listDegree b) (factor a b s * t))
    else none

private theorem evaluate_sound (rows : List Row) (a b : List ℤ) (z : ℤ)
    (h : evaluate a b rows = some z) :
    resultant (ofCoeffList a) (ofCoeffList b) (listDegree a) (listDegree b) = z := by
  induction rows generalizing a b z with
  | nil =>
    simp only [evaluate] at h
    split at h
    · rename_i hb
      simpa [hb] using h
    · contradiction
  | cons s ss ih =>
    simp only [evaluate] at h
    split at h
    · rename_i hrow
      obtain ⟨t, ht, hdiv⟩ := Option.bind_eq_some_iff.mp h
      have hrec := row_sound hrow
      rw [ih _ _ _ ht] at hrec
      unfold divideChecked at hdiv
      split at hdiv
      · rename_i hquot
        obtain ⟨hnz, heq⟩ := hquot
        exact mul_left_cancel₀ hnz (hrec.trans ((Option.some.inj hdiv) ▸ heq.symm))
      · contradiction
    · contradiction

/-- Verify a claimed integer resultant. Top-degree zero padding is rejected in
the input pair so the declared dimensions agree with both true degrees. -/
def verify (a b : List ℤ) (rows : List Row) (z : ℤ) : Bool :=
  decide (a.getD (listDegree a) 0 ≠ 0 ∧ b.getD (listDegree b) 0 ≠ 0 ∧ evaluate a b rows = some z)

/-- An accepted certificate proves the exact usual resultant of the two inputs. -/
theorem verify_sound {a b : List ℤ} {rows : List Row} {z : ℤ}
    (h : verify a b rows z = true) : resultant (ofCoeffList a) (ofCoeffList b) = z := by
  obtain ⟨ha, hb, hv⟩ := of_decide_eq_true h
  rw [degree_exact _ ha, degree_exact _ hb]
  exact evaluate_sound rows a b z hv

/-- The same certificate verifies a resultant after an injective change of coefficients,
in particular over the rationals for the number-field norm. -/
theorem verify_sound_map {K : Type*} [CommRing K] (φ : ℤ →+* K) (hφ : Function.Injective φ)
    {a b : List ℤ} {rows : List Row} {z : ℤ} (h : verify a b rows z = true) :
    resultant (ofCoeffList (a.map φ)) (ofCoeffList (b.map φ)) = φ z := by
  rw [← map_ofCoeffList, ← map_ofCoeffList, natDegree_map_eq_of_injective hφ,
    natDegree_map_eq_of_injective hφ, resultant_map_map, verify_sound h]

end Proofs.Beal.ElevenResultantCertificate
