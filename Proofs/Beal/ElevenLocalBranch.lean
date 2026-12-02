module

public import Proofs.Beal.ElevenDyadicCompletion
public import Proofs.Beal.ElevenAffineRing
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-! # The dyadic branch quintic remains irreducible

The two factors 2−t and 2+t are units in the completed coefficient ring.
Consequently the curve constant has order −2 at its uniformizer 2, which
precludes a fifth root in the fraction field.
-/

@[expose] public section

namespace Proofs.Beal.ElevenLocalBranch

open NumberField IsDedekindDomain ElevenDyadicCompletion ElevenGoodReduction
open scoped NumberField WithZero

local notation "R" => ElevenDyadicCompletion.Ring
local notation "K" => ElevenDyadicCompletion.LocalField
local notation "OK" => 𝓞 ElevenRealField

/-- The height-one prime (2) in the completed dyadic coefficient ring. -/
noncomputable def dyadicPlace : HeightOneSpectrum R :=
  ⟨maximal, (inferInstance : maximal.IsMaximal).isPrime, by simp [maximal]⟩

theorem valuation_two : dyadicPlace.valuation K 2 = WithZero.exp (-1 : ℤ) := by
  rw [← map_ofNat (algebraMap R K) 2, dyadicPlace.valuation_of_algebraMap]
  exact dyadicPlace.intValuation_singleton two_ne_zero rfl

private theorem valuation_integral_unit {a : OK} (ha : Ideal.Quotient.mk dyadicIdeal a ≠ 0) :
    dyadicPlace.valuation K (embed (a : ElevenRealField)) = 1 := by
  rw [embed_integral, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  change algebraMap OK R a ∉ maximal
  rw [← ker_reduction]
  exact ha

/-- Both trace factors are dyadic units. -/
theorem valuation_trace_factors :
    dyadicPlace.valuation K (embed (2-realTraceElement)) = 1 ∧
    dyadicPlace.valuation K (embed (2+realTraceElement)) = 1 := by
  have htwo : (2 : ResidueField) = 0 := CharP.cast_eq_zero _ 2
  have ht : Ideal.Quotient.mk dyadicIdeal elevenRealTrace ≠ 0 := by
    simpa [residuePi, htwo] using residuePi_ne_zero
  exact ⟨valuation_integral_unit (a := 2-elevenRealTrace) (by simpa [map_ofNat, htwo] using ht),
    valuation_integral_unit (a := 2+elevenRealTrace) (by simpa [map_ofNat, htwo] using ht)⟩

/-- In multiplicative valuation notation, additive order −2 is exp(2). -/
theorem valuation_curveConstant :
    dyadicPlace.valuation K (embed elevenCurveConstant) = WithZero.exp (2 : ℤ) := by
  obtain ⟨hm,hp⟩ := valuation_trace_factors
  unfold elevenCurveConstant
  rw [map_div₀, map_mul, map_pow, map_ofNat, map_div₀, map_mul, map_pow, hm, hp]
  rw [show (4 : K) = 2^2 by norm_num, map_pow, valuation_two]
  norm_num [← WithZero.exp_nsmul, ← WithZero.exp_neg]

/-- The branch polynomial of the localized curve defines a degree-five field. -/
theorem branch_irreducible :
    Irreducible (ElevenAffineRing.branchPolynomial (embed elevenCurveConstant)) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5)
  intro x hx
  have h := congrArg (fun y : K ↦ WithZero.log (dyadicPlace.valuation K y)) hx
  simp only [map_pow, WithZero.log_pow, valuation_curveConstant, WithZero.log_exp, nsmul_eq_mul] at h
  omega

end Proofs.Beal.ElevenLocalBranch
