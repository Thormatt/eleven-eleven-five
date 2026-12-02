module

public import Mathlib.Algebra.QuadraticAlgebra.BaseChange
public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.FieldTheory.Perfect

/-! # Integral closure of the monic affine curve

For squarefree `F`, an element of `k(X)[√F]` integral over `k[X]` has polynomial
coordinates. Its trace determines the first coordinate. The norm then shows
that the square of the reduced denominator of the second coordinate divides
`F`. This identifies the affine coordinate ring as the integral closure.
-/

@[expose] public section

namespace Proofs.Beal.ElevenAffineDedekind

open Polynomial QuadraticAlgebra

variable {k : Type*} [Field k]

private noncomputable abbrev ι := algebraMap k[X] (RatFunc k)

private theorem polynomial_of_sq_mul (F : k[X]) (hF : Squarefree F) (v : RatFunc k)
    (h : ι F * v ^ 2 ∈ Set.range ι) : v ∈ Set.range ι := by
  obtain ⟨w, hw⟩ := h
  have hd : ι v.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero v)
  have he : w * v.denom ^ 2 = F * v.num ^ 2 := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul, map_pow]
    rw [hw, mul_assoc, ← mul_pow, ← (div_eq_iff hd).mp v.num_div_denom]
  have hdvd : v.denom ^ 2 ∣ F * v.num ^ 2 := ⟨w, he.symm.trans (mul_comm _ _)⟩
  have hcop : IsCoprime (v.denom ^ 2) (v.num ^ 2) :=
    v.isCoprime_num_denom.symm.pow_left.pow_right
  have hu := hF v.denom (by simpa [pow_two] using hcop.dvd_of_dvd_mul_right hdvd)
  exact ⟨v.num, by simpa [(RatFunc.monic_denom v).eq_one_of_isUnit hu] using v.num_div_denom⟩

attribute [local instance] QuadraticAlgebra.algebra

private abbrev Curve (F : k[X]) := QuadraticAlgebra k[X] F 0
private abbrev Generic (F : k[X]) := QuadraticAlgebra (RatFunc k) (ι F) (ι 0)

/-- The affine ring in polynomial coordinates is the integral closure in the generic fiber. -/
theorem integralClosure [CharZero k] (F : k[X]) (hF : Squarefree F) :
    IsIntegralClosure (QuadraticAlgebra k[X] F 0) k[X]
      (QuadraticAlgebra (RatFunc k) (algebraMap k[X] (RatFunc k) F)
        (algebraMap k[X] (RatFunc k) 0)) where
  algebraMap_injective := mapRingHom_injective ι F 0 (RatFunc.algebraMap_injective k)
  isIntegral_iff := by
    intro z
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := trace_mem_range_of_isIntegral hz
      obtain ⟨n, hn⟩ := norm_mem_range_of_isIntegral hz
      have ht' : ι t = 2 * z.re := by simpa [trace_def] using ht
      have hre : z.re ∈ Set.range ι := by
        refine ⟨C ((2 : k)⁻¹) * t, ?_⟩
        rw [map_mul, ht']
        change (algebraMap k (RatFunc k)) ((2 : k)⁻¹) * (2 * z.re) = z.re
        rw [map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
      obtain ⟨p, hp⟩ := hre
      have hn' : ι n = z.re * z.re - ι F * z.im * z.im := by simpa [norm_def] using hn
      obtain ⟨q, hq⟩ := polynomial_of_sq_mul F hF z.im ⟨p ^ 2 - n, by
        rw [map_sub, map_pow, hp, hn']; ring⟩
      exact ⟨⟨p, q⟩, QuadraticAlgebra.ext hp hq⟩
    · rintro ⟨u, rfl⟩
      exact (Algebra.IsIntegral.isIntegral u).map (IsScalarTower.toAlgHom k[X] (Curve F) (Generic F))

/-- A monic double cover branched over a nonconstant squarefree polynomial is Dedekind. -/
theorem isDedekindDomain [CharZero k] (F : k[X]) (hF : Squarefree F) (huF : ¬IsUnit F) :
    IsDedekindDomain (QuadraticAlgebra k[X] F 0) := by
  let : Fact (∀ r : RatFunc k, r ^ 2 ≠ ι F + ι (0 : k[X]) * r) := ⟨by
    intro r hr
    have hr' : r ^ 2 = ι F := by simpa using hr
    obtain ⟨p, hp⟩ := polynomial_of_sq_mul F hF r ⟨F ^ 2, by
      rw [hr', map_pow, pow_two]⟩
    have hp' : p * p = F := RatFunc.algebraMap_injective k (by
      rw [map_mul, hp, ← pow_two, hr'])
    have hu := hF p (dvd_of_eq hp')
    exact huF (hp' ▸ hu.mul hu)⟩
  let : IsDomain (Curve F) :=
    (mapRingHom_injective ι F 0 (RatFunc.algebraMap_injective k)).isDomain _
  let := integralClosure F hF
  exact IsIntegralClosure.isDedekindDomain k[X] (RatFunc k) (Generic F) (Curve F)

/-- For the quintic curve, a nonzero constant suffices for the affine ring to be Dedekind. -/
theorem quintic_isDedekindDomain [CharZero k] (c : k) (hc : c ≠ 0) :
    IsDedekindDomain (QuadraticAlgebra k[X] (X ^ 5 - C c) 0) := by
  apply isDedekindDomain _ (separable_X_pow_sub_C c (by norm_num) hc).squarefree
  intro hu
  have h := natDegree_eq_zero_of_isUnit hu
  simp at h

end Proofs.Beal.ElevenAffineDedekind
