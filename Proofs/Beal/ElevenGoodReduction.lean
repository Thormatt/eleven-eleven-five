module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Proofs.Beal.ElevenTraceField
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.LinearCombination

/-!
# Reduced Mumford pairs on the dyadic special fibre

On the good model π(W² + W) = X⁵ − 1 in characteristic two, the
hyperelliptic involution takes W to W + 1. On positive-degree reduced
Mumford pairs this substitution has no fixed points.
-/

@[expose] public section

namespace Proofs.Beal.ElevenGoodReduction

open Polynomial
open scoped Polynomial

variable {k : Type*} [Field k]

/-- A positive-degree reduced Mumford representative for W² + W = f(X). -/
@[ext] structure PositivePair (f : k[X]) where
  u : k[X]
  v : k[X]
  monic : u.Monic
  positive : 0 < u.natDegree
  le_two : u.natDegree ≤ 2
  reduced : v.degree < u.degree
  divides : u ∣ v^2 + v - f

/-- The extra representative is the neutral pair (1,0). -/
abbrev ReducedPair (f : k[X]) := Option (PositivePair f)

/-- Monicity and reducedness force the degree-zero pair to be (1,0). -/
theorem degree_zero_pair {u v : k[X]} (hm : u.Monic) (hu : u.natDegree = 0)
    (hv : v.degree < u.degree) : u = 1 ∧ v = 0 := by
  have heq : u = 1 := by
    have hcoeff : u.coeff 0 = 1 := by simpa [leadingCoeff, hu] using hm.leadingCoeff
    rw [eq_C_of_natDegree_eq_zero hu, hcoeff, map_one]
  refine ⟨heq, ?_⟩
  by_contra hn
  rw [heq, degree_one, degree_eq_natDegree hn] at hv
  exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp hv)

private theorem eq_of_first_three {u v : k[X]} (hu : u.natDegree ≤ 2)
    (hv : v.natDegree ≤ 2) (h : ∀ i : Fin 3, u.coeff i = v.coeff i) : u = v := by
  ext i
  by_cases hi : i < 3
  · exact h ⟨i, hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < i)]

instance {f : k[X]} [Finite k] : Finite (PositivePair f) := by
  apply Finite.of_injective (fun p : PositivePair f =>
    ((fun i : Fin 3 => p.u.coeff i), (fun i : Fin 3 => p.v.coeff i)))
  intro p q h
  apply PositivePair.ext
  · exact eq_of_first_three p.le_two q.le_two (congrFun (congrArg Prod.fst h))
  · exact eq_of_first_three ((natDegree_le_natDegree p.reduced.le).trans p.le_two)
      ((natDegree_le_natDegree q.reduced.le).trans q.le_two) (congrFun (congrArg Prod.snd h))

section CharacteristicTwo

variable [CharP k 2] {f : k[X]}

/-- In positive degree the conjugate ordinate v+1 is already reduced. -/
noncomputable def conjugate (p : PositivePair f) : PositivePair f where
  u := p.u
  v := p.v + 1
  monic := p.monic
  positive := p.positive
  le_two := p.le_two
  reduced := by
    apply lt_of_le_of_lt (degree_add_le _ _) (max_lt p.reduced ?_)
    rw [degree_one, degree_eq_natDegree p.monic.ne_zero]
    exact WithBot.coe_lt_coe.mpr p.positive
  divides := by
    have h2 : (2 : k[X]) = 0 := CharP.cast_eq_zero _ 2
    convert p.divides using 1
    congr 1
    linear_combination (p.v + 1) * h2

theorem conjugate_involutive : Function.Involutive (conjugate (f := f)) := by
  intro p
  apply PositivePair.ext
  · rfl
  · change p.v + 1 + 1 = p.v
    rw [add_assoc, one_add_one_eq_two]
    simp [show (2 : k[X]) = 0 from CharP.cast_eq_zero _ 2]

theorem conjugate_ne (p : PositivePair f) : conjugate p ≠ p := by
  intro h
  have heq : p.v + 1 = p.v := congrArg PositivePair.v h
  exact one_ne_zero (add_eq_left.mp heq)

/-- The neutral pair is the only fixed reduced representative. -/
theorem conjugate_fixed_iff (p : ReducedPair f) :
    p.map conjugate = p ↔ p = none := by
  cases p with
  | none => simp
  | some q => simp [conjugate_ne]

/-- The complete finite set of reduced polynomial representatives has odd cardinality. -/
theorem odd_card_reducedPair [Finite k] (f : k[X]) : Odd (Nat.card (ReducedPair f)) := by
  classical
  let := Fintype.ofFinite (PositivePair f)
  have hsum : ∑ _x : PositivePair f, (1 : ZMod 2) = 0 :=
    Finset.sum_ninvolution conjugate (fun _ => by decide)
      (fun p _ => conjugate_ne p) (fun _ => Finset.mem_univ _) conjugate_involutive
  have heven : Even (Fintype.card (PositivePair f)) :=
    ZMod.natCast_eq_zero_iff_even.mp (by simpa using hsum)
  rw [ReducedPair, Finite.card_option, Nat.card_eq_fintype_card]
  obtain ⟨n, hn⟩ := heven
  exact ⟨n, by omega⟩

/-- The trace parameter π = 2 − t is nonzero in the residue field. -/
theorem pi_ne_zero {t : k} (ht : elevenTracePolynomial t = 0) : 2 - t ≠ 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero _ 2
  intro h
  have ht0 : t = 0 := by simpa [h2] using h
  simp [elevenTracePolynomial, ht0] at ht

/-- The specialization of the Mumford parity result to the good model. -/
theorem odd_card_special_fibre_pairs [Finite k] (π : k) :
    Odd (Nat.card (ReducedPair (C π⁻¹ * (X^5 - 1)))) :=
  odd_card_reducedPair _

/-- On the finite chart the partial derivative with respect to W is the constant π. -/
theorem derivative_affine (π x : k) :
    (C π * (X^2 + X) - C (x^5 - 1)).derivative = C π := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero _ 2
  simp [derivative_pow, h2]

end CharacteristicTwo

/-- At the infinity point the partial derivative with respect to z is −1. -/
theorem derivative_infinity (π : k) :
    ((C π * (C (0 : k)^2 + X^3 * C 0) - (X - X^6)).derivative).eval 0 = -1 := by
  simp [derivative_pow]

/-- Over z = 0, the infinity chart π(V² + z³V) = z − z⁶ has exactly V = 0. -/
theorem infinity_chart_fibre {π : k} (hπ : π ≠ 0) (V : k) :
    π * (V^2 + 0^3 * V) = 0 - 0^6 ↔ V = 0 := by simp [hπ]

/-- The points in the affine chart π(W² + W) = X⁵ − 1. -/
abbrev AffinePoint (π : k) := {p : k × k // π * (p.2^2 + p.2) = p.1^5 - 1}

/-- Adjoin the one point above infinity to the affine chart. -/
abbrev CurvePoint (π : k) := Option (AffinePoint π)

private theorem fifth_power_inverse [Fintype k] (e m : ℕ)
    (h : 5*e = 1 + (Fintype.card k - 1)*m) (a : k) : (a^5)^e = a := by
  rw [← pow_mul, h, pow_add, pow_one]
  by_cases ha : a = 0
  · simp [ha]
  · rw [pow_mul, FiniteField.pow_card_sub_one_eq_one a ha, one_pow, mul_one]

/-- Where fifth powering permutes the field, each ordinate occurs exactly once. -/
noncomputable def ordinateEquiv [Fintype k] (π : k) (e m : ℕ)
    (h : 5*e = 1 + (Fintype.card k - 1)*m) : AffinePoint π ≃ k where
  toFun p := p.val.2
  invFun w := ⟨⟨(π*(w^2+w)+1)^e, w⟩, by
    dsimp
    rw [← pow_mul, Nat.mul_comm e 5, pow_mul, fifth_power_inverse e m h, add_sub_cancel_right]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change (π*(p.val.2^2+p.val.2)+1)^e = p.val.1
      rw [p.property, sub_add_cancel, fifth_power_inverse e m h]
    · rfl
  right_inv _ := rfl

/-- The good model has 33 points over a field of order 32. -/
theorem card_curvePoint_32 [Fintype k] (q : Fintype.card k = 32) (π : k) :
    Nat.card (CurvePoint π) = 33 := by
  rw [CurvePoint, Finite.card_option, Nat.card_congr (ordinateEquiv π 25 4 (by rw [q])),
      Nat.card_eq_fintype_card, q]

/-- The good model has 1,025 points over the quadratic extension of the residue field. -/
theorem card_curvePoint_1024 [Fintype k] (q : Fintype.card k = 1024) (π : k) :
    Nat.card (CurvePoint π) = 1025 := by
  rw [CurvePoint, Finite.card_option, Nat.card_congr (ordinateEquiv π 614 3 (by rw [q])),
      Nat.card_eq_fintype_card, q]

section DyadicPrime

open NumberField

/-- The trace polynomial forces multiplicative order 31 at any prime over 2. -/
theorem orderOf_trace {t : k} (ht : elevenTracePolynomial t = 0) (h2 : (2 : k) = 0) :
    orderOf t = 31 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply orderOf_eq_prime
  · unfold elevenTracePolynomial at ht
    linear_combination
      (t^26+t^25+t^24+t^21+t^20+t^18+t^17+t^16+t^15+t^14+t^12+t^8+t^5+t^3+t+1)*ht +
      (-t^30+t^29+3*t^28+2*t^27-t^26-3*t^25+t^24+3*t^23-t^22-t^21+2*t^20+t^19+
        t^18+t^17-t^16+t^14-2*t^13-t^12+2*t^11+t^10-2*t^9+t^8+t^7+3*t^3-2*t-1)*h2
  · rintro rfl
    norm_num [elevenTracePolynomial] at ht

/-- The principal ideal generated by two in the actual quintic integer ring. -/
noncomputable abbrev dyadicIdeal : Ideal (𝓞 ElevenRealField) := Ideal.span {(2 : 𝓞 ElevenRealField)}

theorem dyadicIdeal_norm : dyadicIdeal.absNorm = 32 := by
  change (Ideal.span {((2 : ℕ) : 𝓞 ElevenRealField)}).absNorm = 32
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, elevenRealField_finrank]
  decide

/-- Two is inert in the real eleventh cyclotomic field. -/
theorem dyadicIdeal_isMaximal : dyadicIdeal.IsMaximal := by
  have hn := dyadicIdeal_norm
  have hnt : dyadicIdeal ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hn
    contradiction
  obtain ⟨J, hJ, hle⟩ := dyadicIdeal.exists_le_maximal hnt
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hn] at hdvd
  let k := (𝓞 ElevenRealField) ⧸ J
  let _ : Field k := Ideal.Quotient.field J
  have hqn : J.absNorm ≠ 0 := by
    intro h
    simp [h] at hdvd
  rw [Ideal.absNorm_eq_natCard] at hqn
  let _ : Finite k := Nat.finite_of_card_ne_zero hqn
  let _ : Fintype k := Fintype.ofFinite k
  let t : k := Ideal.Quotient.mk J elevenRealTrace
  have ht : elevenTracePolynomial t = 0 := by
    convert congrArg (Ideal.Quotient.mk J) elevenRealTrace_eq_zero using 1 <;>
      norm_num [t, elevenTracePolynomial, map_ofNat]
  have h2 : (2 : k) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk J) 2, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (by simp))
  have ht0 : t ≠ 0 := by
    rintro h
    simp [h, elevenTracePolynomial] at ht
  have hord := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one t ht0)
  rw [orderOf_trace ht h2] at hord
  have hcard : 1 < Fintype.card k := Fintype.one_lt_card
  have hlo := Nat.le_of_dvd (by omega : 0 < Fintype.card k - 1) hord
  have hqn' : Fintype.card k = J.absNorm := by
    rw [Ideal.absNorm_eq_natCard, ← Nat.card_eq_fintype_card]
  rw [hqn'] at hlo
  have h32 : J.absNorm = 32 := by
    have := Nat.le_of_dvd (by decide : 0 < 32) hdvd
    omega
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  rw [hI, map_mul, h32] at hn
  have hI1 : I.absNorm = 1 := by omega
  rw [Ideal.absNorm_eq_one_iff.mp hI1, Ideal.mul_top] at hI
  exact hI ▸ hJ

/-- The field of order 32 used for reduction, given as the actual integer-ring quotient. -/
abbrev ResidueField := (𝓞 ElevenRealField) ⧸ dyadicIdeal

noncomputable instance : Field ResidueField :=
  @Ideal.Quotient.field _ _ dyadicIdeal dyadicIdeal_isMaximal

theorem residueField_card : Nat.card ResidueField = 32 := by
  rw [← Ideal.absNorm_eq_natCard]
  exact dyadicIdeal_norm

noncomputable instance : Fintype ResidueField := by
  let : Finite ResidueField := Nat.finite_of_card_ne_zero (by rw [residueField_card]; decide)
  exact Fintype.ofFinite ResidueField

instance : CharP ResidueField 2 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
  change (2 : ResidueField) = 0
  rw [← map_ofNat (Ideal.Quotient.mk dyadicIdeal) 2, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

/-- Coefficient of the integral good model in the actual special fibre. -/
noncomputable abbrev residuePi : ResidueField :=
  2 - Ideal.Quotient.mk dyadicIdeal elevenRealTrace

theorem residuePi_ne_zero : residuePi ≠ 0 := by
  apply pi_ne_zero
  convert congrArg (Ideal.Quotient.mk dyadicIdeal) elevenRealTrace_eq_zero using 1 <;>
    norm_num [elevenTracePolynomial, map_ofNat]

theorem odd_card_dyadic_pairs :
    Odd (Nat.card (ReducedPair (C residuePi⁻¹ * (X^5 - 1)))) :=
  odd_card_special_fibre_pairs _

/-- A Mumford representation of the reduction group puts every dyadic half of a
kernel point back in the kernel. Only the bijection of underlying sets is needed. -/
theorem dyadic_halves_in_kernel {G J : Type*} [AddGroup G] [AddGroup J] (red : G →+ J)
    (repr : J ≃ ReducedPair (C residuePi⁻¹ * (X^5 - 1)))
    {D P : G} (hD : red D = 0) (n : ℕ) (hP : (2^n : ℕ) • P = D) : red P = 0 := by
  have hodd : Odd (Nat.card J) := Nat.card_congr repr ▸ odd_card_dyadic_pairs
  apply (hodd.coprime_two_right.pow_right n).nsmul_right_bijective.injective
  calc
    (2^n : ℕ) • red P = red ((2^n : ℕ) • P) := (map_nsmul red _ P).symm
    _ = (2^n : ℕ) • (0 : J) := by rw [hP, hD, nsmul_zero]

theorem card_dyadic_curvePoint : Nat.card (CurvePoint residuePi) = 33 :=
  card_curvePoint_32 (by rw [← Nat.card_eq_fintype_card, residueField_card]) _

theorem card_quadratic_curvePoint {L : Type*} [Field L] [Fintype L] [Algebra ResidueField L]
    (h : Module.finrank ResidueField L = 2) :
    Nat.card (CurvePoint (algebraMap ResidueField L residuePi)) = 1025 := by
  apply card_curvePoint_1024
  rw [Module.card_eq_pow_finrank (K := ResidueField), h, ← Nat.card_eq_fintype_card,
    residueField_card]
  decide

end DyadicPrime

end Proofs.Beal.ElevenGoodReduction
