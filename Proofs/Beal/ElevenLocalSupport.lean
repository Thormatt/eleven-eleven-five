module

public import Proofs.Beal.ElevenSelmerSupport
public import Proofs.Beal.ElevenDiskKummer
public import Mathlib.RingTheory.Valuation.Integers

/-! # Local support of a point on the monic quintic curve

At a good prime the branch root and its derivative are valuation units.
Near the root the first-order term controls the valuation. At a pole the
leading fifth power controls it. In both cases the curve equation forces
an even order for the linear Kummer value.
-/

@[expose] public section

namespace Proofs.Beal.ElevenLocalSupport

open IsDedekindDomain NumberField ElevenSelmerUnits
open scoped NumberField

local notation "L" => ElevenSelmerField
local notation "OL" => 𝓞 ElevenSelmerField
local notation "ι" => algebraMap ElevenRealField ElevenSelmerField

private theorem valuation_one_of_divides (v : HeightOneSpectrum OL)
    (hv : (110 : OL) ∉ v.asIdeal) {d : OL} (hd : d ∣ 110) :
    v.valuation L (d : L) = 1 := by
  apply (v.valuation_eq_one_iff_notMem (K := L)).mpr
  intro hm
  obtain ⟨q,hq⟩ := hd
  exact hv (hq ▸ v.asIdeal.mul_mem_right q hm)

/-- At every prime outside the support, 5, the branch root and the curve constant are units. -/
theorem good_valuations (v : HeightOneSpectrum OL) (hv : (110 : OL) ∉ v.asIdeal) :
    v.valuation L 5 = 1 ∧ v.valuation L elevenSelmerTheta = 1 ∧
      v.valuation L (ι elevenCurveConstant) = 1 := by
  let t : OL := algebraMap (𝓞 ElevenRealField) OL elevenRealTrace
  have ht : elevenTracePolynomial t = 0 := by
    simpa only [t, elevenTracePolynomial, map_add, map_sub, map_pow, map_mul, map_ofNat,
      map_one, map_zero] using congrArg (algebraMap (𝓞 ElevenRealField) OL) elevenRealTrace_eq_zero
  have htm : (2-t)*(t^4+3*t^3+2*t^2+t+5) = 11 := by
    unfold elevenTracePolynomial at ht
    linear_combination -ht
  have htp : (2+t)*(t^4-t^3-2*t^2+t+1) = 1 := by
    unfold elevenTracePolynomial at ht
    linear_combination ht
  have hcast : algebraMap OL L t = ι realTraceElement := rfl
  have hm : v.valuation L (ι (2-realTraceElement)) = 1 := by
    have hd : 2-t ∣ (110 : OL) :=
      (show 2-t ∣ (11 : OL) from ⟨_, htm.symm⟩).trans ⟨10, by norm_num⟩
    have h := valuation_one_of_divides v hv hd
    change v.valuation L (algebraMap OL L (2-t)) = 1 at h
    rw [map_sub, map_ofNat, hcast] at h
    rwa [map_sub, map_ofNat]
  have hp : v.valuation L (ι (2+realTraceElement)) = 1 := by
    have hd : 2+t ∣ (110 : OL) := (show 2+t ∣ 1 from ⟨_, htp.symm⟩).trans (one_dvd _)
    have h := valuation_one_of_divides v hv hd
    change v.valuation L (algebraMap OL L (2+t)) = 1 at h
    rw [map_add, map_ofNat, hcast] at h
    rwa [map_add, map_ofNat]
  have h2 : v.valuation L 2 = 1 := valuation_one_of_divides v hv (d := 2) ⟨55, by norm_num⟩
  have h5 : v.valuation L 5 = 1 := valuation_one_of_divides v hv (d := 5) ⟨22, by norm_num⟩
  have h4 : v.valuation L 4 = 1 := by rw [show (4 : L) = 2^2 by norm_num, map_pow, h2, one_pow]
  have hc : v.valuation L (ι elevenCurveConstant) = 1 := by
    unfold elevenCurveConstant
    rw [map_div₀, map_mul, map_pow, map_ofNat, map_div₀, map_mul, map_pow, hm, hp, h4]
    simp
  refine ⟨h5, ?_, hc⟩
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 5 ≠ 0)).mp
  rw [← map_pow, elevenSelmerTheta_pow]
  exact hc

section Valuations

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- The valuation of the translated quintic equals its linear term on the open unit ball. -/
theorem valuation_near_root (V : Valuation F Γ) {θ t : F}
    (hθ : V θ = 1) (h5 : V 5 = 1) (ht : V t < 1) :
    V ((t+θ)^5-θ^5) = V t := by
  let T : V.integer := ⟨t, ht.le⟩
  let H : V.integer := ⟨θ, hθ.le⟩
  let q := 10*θ^3+t*(10*θ^2+t*(5*θ+t))
  have hq : V q ≤ 1 := by
    have h := (V.mem_integer_iff _).mp (10*H^3+T*(10*H^2+T*(5*H+T)) : V.integer).property
    have c10 : ((10 : V.integer) : F) = 10 := rfl
    have c5 : ((5 : V.integer) : F) = 5 := rfl
    simpa [q, H, T, c10, c5] using h
  have hsmall : V (t*q) < 1 := by
    rw [map_mul]
    calc V t * V q ≤ V t * 1 := by gcongr
         _ < 1 := by simpa using ht
  have hunit : V (5*θ^4) = 1 := by rw [map_mul, map_pow, h5, hθ]; simp
  have Hq : V (5*θ^4+t*q) = 1 :=
    (V.map_add_eq_of_lt_left (hunit ▸ hsmall)).trans hunit
  rw [show (t+θ)^5-θ^5=t*(5*θ^4+t*q) by dsimp [q]; ring, map_mul, Hq, mul_one]

/-- At a pole, the leading fifth power has strictly greater valuation than the constant. -/
theorem valuation_at_pole (V : Valuation F Γ) {θ t : F} (hθ : V θ = 1) (ht : 1 < V t) :
    V ((t+θ)^5-θ^5) = V t ^ 5 := by
  have hx := V.map_add_eq_of_lt_left (x := t) (y := θ) (hθ ▸ ht)
  have hd : V (θ^5) < V ((t+θ)^5) := by
    rw [map_pow, map_pow, hθ, hx, one_pow]
    exact one_lt_pow₀ ht (by decide)
  rw [V.map_sub_eq_of_lt_left hd, map_pow, hx]

end Valuations

private theorem even_order_of_odd_power {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) (t : Kˣ)
    {y : K} {n : ℕ} (hn : n = 1 ∨ n = 5) (h : v.valuation K (y^2) = v.valuation K (t^n : Kˣ)) :
    2 ∣ ord v t := by
  have hy : y ≠ 0 := by
    intro hy
    exact ((v.valuation K).ne_zero_iff.mpr (t^n).ne_zero) (by simpa [hy] using h.symm)
  let Y := Units.mk0 y hy
  have hv : v.valuationOfNeZero (Y^2) = v.valuationOfNeZero (t^n) := WithZero.coe_inj.mp (by
    simpa only [v.valuationOfNeZero_eq, Units.val_pow_eq_pow_val, Y, Units.val_mk0] using h)
  have ho : ord v (Y^2) = ord v (t^n) := congrArg (fun z : Multiplicative ℤ ↦ -z.toAdd) hv
  rw [ord_pow, ord_pow] at ho
  rcases hn with rfl | rfl <;> omega

/-- At a height-one place with unit `5` and unit branch root, the linear factor has even order. -/
theorem point_order_even {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) (t : Kˣ) {θ y : K}
    (hθ : v.valuation K θ = 1) (h5 : v.valuation K 5 = 1)
    (he : y^2 = ((t : K)+θ)^5-θ^5) : 2 ∣ ord v t := by
  rcases lt_trichotomy (v.valuation K (t : K)) 1 with h | h | h
  · apply even_order_of_odd_power v t (y := y) (Or.inl rfl)
    rw [he, valuation_near_root (v.valuation K) hθ h5 h, pow_one]
  · have hh : v.valuationOfNeZero t = 1 := WithZero.coe_inj.mp (by
      simpa only [v.valuationOfNeZero_eq, WithZero.coe_one] using h)
    simp [ord, hh]
  · apply even_order_of_odd_power v t (y := y) (Or.inr rfl)
    rw [he, valuation_at_pole (v.valuation K) hθ h, Units.val_pow_eq_pow_val, map_pow]

open ElevenDiskKummer ElevenAffinePoints

/-- The signed Kummer factor of each finite point has even order away from 2, 5 and 11. -/
theorem elevenPointUnit_supported {x y : ElevenRealField} (hpoint : y^2 = x^5-elevenCurveConstant) :
    squareClass L (elevenPointUnit x) ∈ Supported elevenSelmerSupport := by
  rw [squareClass_mem_elevenSelmerSupport_iff]
  intro v hv
  obtain ⟨h5,hθ,_⟩ := good_valuations v hv
  apply point_order_even v _ hθ h5 (y := ι y)
  rw [elevenPointUnit_val, sub_add_cancel, elevenSelmerTheta_pow, ← map_pow, hpoint,
    map_sub, map_pow]

/-- The class-group Kummer map sends a rational affine point into the supported subgroup. -/
theorem elevenKummer_point_supported {x y : ElevenRealField} (hpoint : y^2 = x^5-elevenCurveConstant) :
    ElevenKummerHom.elevenKummerHom (elevenPointClass hpoint) ∈ Supported elevenSelmerSupport := by
  rw [elevenKummer_point]
  exact elevenPointUnit_supported hpoint

end Proofs.Beal.ElevenLocalSupport
