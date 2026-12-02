module

public import Proofs.Beal.ElevenChartKummer
public import Proofs.Beal.ElevenDyadicLocalSquares
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Cleared integral chart numerators and their dyadic residue classes -/

@[expose] public section

namespace Proofs.Beal.ElevenChartResidues

open ElevenCurveLocalization ElevenChartKummer ElevenSelmerUnits

variable {R S : Type*} [CommRing R] [CommRing S]

def numerator (b r s : S) : S :=
  25*(1-b^2)^2 - 25*r*b^2*(1-b^2) + 25*s*b^4

theorem map_numerator (j : R →+* S) (b r s : R) :
    j (numerator b r s) = numerator (j b) (j r) (j s) := by
  simp only [numerator, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one]

/-- Four-congruent inputs have congruent numerators modulo the twelfth power of b. -/
theorem numerator_congr_four (j : R →+* S) {b ε : S} (h2 : (2:S) = b^5*ε)
    {r s r' s' : R} (hr : (4:R) ∣ r-r') (hs : (4:R) ∣ s-s') :
    b^12 ∣ numerator b (j r) (j s) - numerator b (j r') (j s') := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hs
  have h4 : (4:S) = b^10*ε^2 := by
    calc (4:S) = 2^2 := by ring
         _ = _ := by rw [h2]; ring
  have hxr := congrArg j hx
  have hys := congrArg j hy
  simp only [map_sub, map_mul, map_ofNat, h4] at hxr hys
  refine ⟨-25*ε^2*j x*(1-b^2) + 25*ε^2*j y*b^2, ?_⟩
  unfold numerator
  linear_combination -25*b^2*(1-b^2)*hxr + 25*b^4*hys

def labelA (b p : S) : S := 25*(1-b^2)^2 - 10*p*b^2*(1-b^2)
def labelB (b p : S) : S := labelA b p + 2*p^2*b^4

theorem numerator_labelA (b c : S) : numerator b (2*c) 0 = labelA b (5*c) := by
  unfold numerator labelA
  ring

theorem numerator_labelB (b c : S) : numerator b (2*c) (2*c^2) = labelB b (5*c) := by
  unfold numerator labelB labelA
  ring

local notation "k" => ElevenDyadicCompletion.LocalField
local notation "O" => ElevenDyadicCompletion.Ring
local notation "E" => LocalBranchField
local notation "ι" => algebraMap k E
local notation "j" => algebraMap O k
local notation "b" => localGenerator

theorem coefficient_val : j ElevenDyadicCompletion.coefficient = pi/5 := by
  apply (eq_div_iff (by norm_num : (5:k) ≠ 0)).mpr
  rw [mul_comm, ← map_ofNat j 5, ← map_mul, ElevenDyadicCompletion.five_mul_coefficient]
  exact (ElevenDyadicCompletion.embed_integral (2-elevenRealTrace)).symm

theorem numerator_local (r s : k) : numerator b (ι r) (ι s) =
    (5*(1-b^2))^2 * phi r s := by
  have hb : beta*(1-b^2) = b^2 := by
    rw [beta_eq_generator]
    exact div_mul_cancel₀ _ one_sub_generator_sq_ne_zero
  calc
    _ = 25*(1-b^2)^2 - 25*ι r*(beta*(1-b^2))*(1-b^2) +
        25*ι s*(beta*(1-b^2))^2 := by rw [hb]; unfold numerator; ring
    _ = _ := by unfold phi; ring

theorem numerator_local_ne_zero (r s : k) : numerator b (ι r) (ι s) ≠ 0 := by
  rw [numerator_local]
  exact mul_ne_zero (pow_ne_zero _ clearing_scalar_ne_zero) (phi_ne_zero r s)

theorem squareClass_numerator_local (r s : k) :
    squareClass E (Units.mk0 (numerator b (ι r) (ι s)) (numerator_local_ne_zero r s)) =
      squareClass E (Units.mk0 (phi r s) (phi_ne_zero r s)) := by
  let d := Units.mk0 (5*(1-b^2)) clearing_scalar_ne_zero
  let t := Units.mk0 (phi r s) (phi_ne_zero r s)
  have he : Units.mk0 (numerator b (ι r) (ι s)) (numerator_local_ne_zero r s) = d^2*t :=
    Units.ext (numerator_local r s)
  rw [he, map_mul, map_pow, ElevenKummerExact.squareClass_pow_two]
  exact one_mul (squareClass E t)

open ElevenDyadicLocalSquares hiding phi
open ElevenDyadicCompletion (coefficient)

local notation "B" => AdjoinRoot.root fR
local notation "α" => AdjoinRoot.of fR

/-- The numerator in the actual integral model of the dyadic branch extension. -/
noncomputable def integralNumerator (r s : O) : A := numerator B (α r) (α s)

theorem integralNumerator_congr_four {r s r' s' : O}
    (hr : (4:O) ∣ r-r') (hs : (4:O) ∣ s-s') :
    B^12 ∣ integralNumerator r s - integralNumerator r' s' :=
  numerator_congr_four α two_eq_A hr hs

theorem phi_integralNumerator (r s : O) :
    algebraMap A E (integralNumerator r s) = numerator b (ι (j r)) (ι (j s)) := by
  rw [algebraMap_A_E, integralNumerator, map_numerator]
  simp only [phi_root, phi_of, algebraMap_R_E]

theorem map_integralNumerator_ne_zero (r s : O) : algebraMap A E (integralNumerator r s) ≠ 0 := by
  rw [phi_integralNumerator]
  exact numerator_local_ne_zero _ _

theorem integralNumerator_ne_zero (r s : O) : integralNumerator r s ≠ 0 :=
  fun hz => map_integralNumerator_ne_zero r s (by rw [hz, map_zero])

theorem squareClass_integralNumerator (r s : O) :
    squareClass E (Units.mk0 (algebraMap A E (integralNumerator r s)) (map_integralNumerator_ne_zero r s)) =
      squareClass E (Units.mk0 (phi (j r) (j s)) (phi_ne_zero _ _)) := by
  calc
    _ = squareClass E (Units.mk0 (numerator b (ι (j r)) (ι (j s))) (numerator_local_ne_zero _ _)) :=
      congrArg (squareClass E) (Units.ext (phi_integralNumerator r s))
    _ = _ := squareClass_numerator_local _ _

private theorem five_mul_coefficient_A : 5 * α coefficient = 2 - α tR := by
  rw [← map_ofNat α 5, ← map_mul, ElevenDyadicCompletion.five_mul_coefficient, map_sub, map_ofNat,
    map_sub, map_ofNat]

theorem integralNumerator_A : integralNumerator (2*coefficient) 0 = chartAloc := by
  rw [integralNumerator, map_mul, map_ofNat, map_zero, numerator_labelA, five_mul_coefficient_A]
  rfl

theorem integralNumerator_B : integralNumerator (2*coefficient) (2*coefficient^2) = chartBloc := by
  rw [integralNumerator, map_mul, map_ofNat, map_mul, map_ofNat, map_pow, numerator_labelB,
    five_mul_coefficient_A]
  rfl

end Proofs.Beal.ElevenChartResidues
