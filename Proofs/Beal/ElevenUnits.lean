module

public import Proofs.Beal.ElevenConjugates
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The four unit characters at 5 in the real eleventh cyclotomic field -/

@[expose] public section

namespace Proofs.Beal.ElevenUnits

/-- Coordinates in the power basis of the quintic extension modulo 25. -/
@[ext] structure Coords where
  c0 : ZMod 25
  c1 : ZMod 25
  c2 : ZMod 25
  c3 : ZMod 25
  c4 : ZMod 25
  deriving DecidableEq

namespace Coords

def one : Coords := ⟨1, 0, 0, 0, 0⟩

def add (x y : Coords) : Coords :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩

def scale (s : ZMod 25) (x : Coords) : Coords :=
  ⟨s*x.c0, s*x.c1, s*x.c2, s*x.c3, s*x.c4⟩

/-- Shift coefficients using t⁵ = −1 − 3t + 3t² + 4t³ − t⁴. -/
def timesT (x : Coords) : Coords :=
  ⟨-x.c4, x.c0-3*x.c4, x.c1+3*x.c4, x.c2+4*x.c4, x.c3-x.c4⟩

def mul (x y : Coords) : Coords :=
  add (scale x.c0 y) (timesT (add (scale x.c1 y) (timesT
    (add (scale x.c2 y) (timesT (add (scale x.c3 y) (timesT (scale x.c4 y))))))))

/-- The bits are listed least significant first. -/
def powBits (x : Coords) : List Bool → Coords
  | [] => one
  | bit :: bits =>
    let y := powBits x bits
    let square := mul y y
    if bit then mul x square else square

def bitsValue : List Bool → ℕ
  | [] => 0
  | bit :: bits => (if bit then 1 else 0) + 2 * bitsValue bits

section Evaluation
variable {R : Type*} [CommRing R] [Algebra (ZMod 25) R] (t : R)

def eval (x : Coords) : R :=
  let f := algebraMap (ZMod 25) R
  f x.c0 + f x.c1*t + f x.c2*t^2 + f x.c3*t^3 + f x.c4*t^4

theorem eval_one : eval t one = 1 := by simp [eval, one]

theorem eval_add (x y : Coords) : eval t (add x y) = eval t x + eval t y := by
  simp only [eval, add, map_add]
  ring

theorem eval_scale (s : ZMod 25) (x : Coords) :
    eval t (scale s x) = algebraMap (ZMod 25) R s * eval t x := by
  simp only [eval, scale, map_mul]
  ring

variable (ht : t^5+t^4-4*t^3-3*t^2+3*t+1=0)
include ht

theorem eval_timesT (x : Coords) : eval t (timesT x) = t * eval t x := by
  simp only [eval, timesT, map_neg, map_sub, map_mul, map_add, map_ofNat]
  linear_combination -algebraMap (ZMod 25) R x.c4 * ht

theorem eval_mul (x y : Coords) : eval t (mul x y) = eval t x * eval t y := by
  simp only [mul, eval_add, eval_timesT t ht, eval_scale]
  simp only [eval]
  ring

theorem eval_powBits (x : Coords) (bits : List Bool) :
    eval t (powBits x bits) = eval t x ^ bitsValue bits := by
  induction bits with
  | nil => simp [powBits, bitsValue, eval_one]
  | cons bit bits ih =>
    cases bit <;>
      simp [powBits, bitsValue, eval_mul t ht, ih, pow_add, two_mul]

end Evaluation

end Coords

private def bits3124 := [false,false,true,false,true,true,false,false,false,false,true,true]

private theorem bitsValue_3124 : Coords.bitsValue bits3124 = 3124 := by decide

/-- Coefficients of the four explicit units in the order of the B6 sieve. -/
def unit0 : Coords := ⟨-2, 0, 1, 0, 0⟩
def unit1 : Coords := ⟨0, 3, 3, -1, -1⟩
def unit2 : Coords := ⟨0, -1, 0, 0, 0⟩
def unit3 : Coords := ⟨-1, -1, 0, 0, 0⟩

/-- The four tangent vectors of the units, given by their 3124th powers. -/
def tangent0 : Coords := ⟨0, 3, 3, 1, 0⟩
def tangent1 : Coords := ⟨1, 3, 3, 1, 3⟩
def tangent2 : Coords := ⟨2, 0, 4, 4, 0⟩
def tangent3 : Coords := ⟨3, 1, 2, 3, 2⟩

def principalUnit (x : Coords) : Coords := Coords.add Coords.one (Coords.scale 5 x)

private theorem character_coordinates :
    Coords.powBits unit0 bits3124 = principalUnit tangent0 ∧
    Coords.powBits unit1 bits3124 = principalUnit tangent1 ∧
    Coords.powBits unit2 bits3124 = principalUnit tangent2 ∧
    Coords.powBits unit3 bits3124 = principalUnit tangent3 := by decide +kernel

/-- The linear combination of tangent vectors belonging to a product of powers. -/
def tangentSum (i j k l : ℕ) : Coords :=
  .add (.add (.add (.scale i tangent0) (.scale j tangent1)) (.scale k tangent2)) (.scale l tangent3)

private theorem tangent_kernel :
    ∀ i j k l : Fin 5, principalUnit (tangentSum i j k l) = Coords.one →
      i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
  decide +kernel

section
variable {R : Type*} [CommRing R] [Algebra (ZMod 25) R] (t : R)
variable (ht : t^5+t^4-4*t^3-3*t^2+3*t+1=0)

/-- The computed coordinates represent the global units used in the descent. -/
theorem eval_units :
    Coords.eval t unit0 = t^2 - 2 ∧
    Coords.eval t unit1 = -t^4 - t^3 + 3*t^2 + 3*t ∧
    Coords.eval t unit2 = -t ∧
    Coords.eval t unit3 = -t - 1 := by
  simp only [Coords.eval, unit0, unit1, unit2, unit3, map_neg, map_ofNat, map_one, map_zero,
    zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  exact ⟨by ring, by ring, by trivial, by ring⟩

private theorem eval_principalUnit (x : Coords) :
    Coords.eval t (principalUnit x) = 1 + 5 * Coords.eval t x := by
  simp [principalUnit, Coords.eval_add, Coords.eval_scale, Coords.eval_one, map_ofNat]

include ht in
theorem unit_characters :
    Coords.eval t unit0 ^ 3124 = 1 + 5 * Coords.eval t tangent0 ∧
    Coords.eval t unit1 ^ 3124 = 1 + 5 * Coords.eval t tangent1 ∧
    Coords.eval t unit2 ^ 3124 = 1 + 5 * Coords.eval t tangent2 ∧
    Coords.eval t unit3 ^ 3124 = 1 + 5 * Coords.eval t tangent3 := by
  obtain ⟨h0,h1,h2,h3⟩ := character_coordinates
  simp only [← bitsValue_3124, ← Coords.eval_powBits t ht, h0, h1, h2, h3,
    eval_principalUnit, and_self]

private theorem principal_mul (a b : R) :
    (1 + 5*a) * (1 + 5*b) = 1 + 5*(a+b) := by
  have h : (25 : R) = 0 := by
    have q := congrArg (algebraMap (ZMod 25) R) (show (25 : ZMod 25) = 0 by decide)
    simpa only [map_ofNat, map_zero] using q
  linear_combination a * b * h

private theorem principal_pow (a : R) (n : ℕ) :
    (1 + 5*a)^n = 1 + 5*((n : R)*a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, principal_mul, Nat.cast_succ, add_mul, one_mul]

include ht in
/-- Independence test valid in any algebra where these five power coordinates are unique. -/
theorem exponents_eq_zero (hinj : Function.Injective (Coords.eval t)) (i j k l : Fin 5)
    (h : (Coords.eval t unit0 ^ (i : ℕ) * Coords.eval t unit1 ^ (j : ℕ) *
           Coords.eval t unit2 ^ (k : ℕ) * Coords.eval t unit3 ^ (l : ℕ)) ^ 3124 = 1) :
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := unit_characters t ht
  simp only [mul_pow, pow_right_comm _ _ 3124, h0, h1, h2, h3, principal_pow, principal_mul] at h
  apply tangent_kernel i j k l
  apply hinj
  simpa only [eval_principalUnit, tangentSum, Coords.eval_add, Coords.eval_scale,
    map_natCast, Coords.eval_one] using h

end

open Polynomial

local instance : Fact (1 < (25 : ℕ)) := ⟨by decide⟩

/-- The residue algebra presented by the integral power basis modulo 25. -/
noncomputable abbrev residuePolynomial : (ZMod 25)[X] := elevenTracePolynomial X
abbrev ResidueRing := AdjoinRoot residuePolynomial
noncomputable abbrev residueTrace : ResidueRing := AdjoinRoot.root residuePolynomial

theorem residueTrace_isRoot : elevenTracePolynomial residueTrace = 0 := by
  have h := AdjoinRoot.mk_self (f := residuePolynomial)
  change AdjoinRoot.mk residuePolynomial (X^5 + X^4 - 4*X^3 - 3*X^2 + 3*X + 1) = 0 at h
  unfold elevenTracePolynomial residueTrace
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, AdjoinRoot.mk_X] using h

private theorem residue_monic : residuePolynomial.Monic := by
  unfold residuePolynomial elevenTracePolynomial
  monicity <;> decide

private noncomputable def Coords.asPolynomial (c : Coords) : (ZMod 25)[X] :=
  C c.c0 + C c.c1 * X + C c.c2 * X^2 + C c.c3 * X^3 + C c.c4 * X^4

private theorem Coords.degree_lt_residue (c : Coords) : c.asPolynomial.degree < residuePolynomial.degree := by
  have h : c.asPolynomial.natDegree ≤ 4 := by unfold Coords.asPolynomial; compute_degree
  have hP : residuePolynomial.natDegree = 5 := by unfold residuePolynomial elevenTracePolynomial; compute_degree <;> decide
  rw [degree_eq_natDegree residue_monic.ne_zero, hP]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (show c.asPolynomial.natDegree < 5 by omega))

private theorem Coords.mk_asPolynomial (c : Coords) :
    AdjoinRoot.mk residuePolynomial c.asPolynomial = Coords.eval residueTrace c := by
  simp only [asPolynomial, eval, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

theorem residue_coords_injective : Function.Injective (Coords.eval residueTrace) := by
  intro a b h
  rw [← Coords.mk_asPolynomial, ← Coords.mk_asPolynomial] at h
  have hp := congrArg (AdjoinRoot.modByMonicHom residue_monic) h
  simp only [AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff residue_monic).mpr a.degree_lt_residue,
    (modByMonic_eq_self_iff residue_monic).mpr b.degree_lt_residue] at hp
  ext
  all_goals
    first
    | simpa [Coords.asPolynomial, coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (·.coeff 0) hp
    | simpa [Coords.asPolynomial, coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (·.coeff 1) hp
    | simpa [Coords.asPolynomial, coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (·.coeff 2) hp
    | simpa [Coords.asPolynomial, coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (·.coeff 3) hp
    | simpa [Coords.asPolynomial, coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (·.coeff 4) hp

/-- On the canonical residue ring, only the zero exponent tuple has trivial character. -/
theorem residue_exponents_eq_zero (i j k l : Fin 5)
    (h : (Coords.eval residueTrace unit0 ^ (i : ℕ) * Coords.eval residueTrace unit1 ^ (j : ℕ) *
           Coords.eval residueTrace unit2 ^ (k : ℕ) * Coords.eval residueTrace unit3 ^ (l : ℕ)) ^ 3124 = 1) :
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 :=
  exponents_eq_zero residueTrace residueTrace_isRoot residue_coords_injective i j k l h

def zetaCoords : Coords := ⟨6, 9, 16, 6, 3⟩
private def rootCoords : Coords := ⟨0, 1, 0, 0, 0⟩
private def inverseZetaSubOne : Coords := ⟨23, 12, 6, 19, 22⟩

/-- A lift of a primitive eleventh root to the residue algebra. -/
noncomputable def residueZeta : ResidueRing := Coords.eval residueTrace zetaCoords

theorem residueZeta_pow_eleven : residueZeta ^ 11 = 1 := by
  have h : Coords.powBits zetaCoords [true,true,false,true] = Coords.one := by decide +kernel
  have e := congrArg (Coords.eval residueTrace) h
  simpa only [Coords.eval_powBits residueTrace residueTrace_isRoot, Coords.eval_one,
    show Coords.bitsValue [true,true,false,true] = 11 by decide, residueZeta] using e

theorem residueZeta_trace : residueZeta + residueZeta ^ 10 = residueTrace := by
  have h : Coords.add zetaCoords (Coords.powBits zetaCoords [false,true,false,true]) =
      rootCoords := by decide +kernel
  have e := congrArg (Coords.eval residueTrace) h
  have hroot : Coords.eval residueTrace rootCoords = residueTrace := by simp [Coords.eval, rootCoords]
  simpa only [Coords.eval_add, Coords.eval_powBits residueTrace residueTrace_isRoot,
    show Coords.bitsValue [false,true,false,true] = 10 by decide, hroot, residueZeta] using e

theorem residueZeta_sub_one_isUnit : IsUnit (residueZeta - 1) := by
  have h : Coords.mul (Coords.add zetaCoords (Coords.scale (-1) Coords.one)) inverseZetaSubOne =
      Coords.one := by decide +kernel
  have e := congrArg (Coords.eval residueTrace) h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Coords.eval residueTrace inverseZetaSubOne, ?_⟩
  simpa [Coords.eval_mul residueTrace residueTrace_isRoot, Coords.eval_add, Coords.eval_scale,
    Coords.eval_one, residueZeta, sub_eq_add_neg] using e

theorem residueZeta_geom : ∑ i ∈ Finset.range 11, residueZeta ^ i = 0 := by
  apply residueZeta_sub_one_isUnit.mul_right_cancel
  rw [geom_sum_mul, residueZeta_pow_eleven, sub_self, zero_mul]

end Proofs.Beal.ElevenUnits
