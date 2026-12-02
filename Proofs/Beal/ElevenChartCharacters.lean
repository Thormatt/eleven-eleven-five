module

public import Proofs.Beal.ElevenChartDiskDepth
public import Proofs.Beal.ElevenChartPoints
public import Proofs.Beal.ElevenChartResidues
public import Proofs.Beal.ElevenDyadicLocalSquares

/-! # The character on the two chart residue classes

Changing either integral chart coordinate by a multiple of four changes the
cleared numerator by a multiple of b¹². Its residue is one, so the local
character, which reads unit coordinates modulo b¹¹, stays constant.
-/

@[expose] public section

namespace Proofs.Beal.ElevenChartCharacters

open Polynomial ElevenDyadicCompletion ElevenCurveLocalization ElevenDyadicMatrix ElevenSelmerUnits
  ElevenChartKummer ElevenChartResidues ElevenDyadicSquares ElevenChartHalving ElevenAffineRing

local notation "O" => ElevenDyadicCompletion.Ring
local notation "k" => LocalField
local notation "E" => LocalBranchField
local notation "A" => ElevenDyadicLocalSquares.A
local notation "b" => AdjoinRoot.root ElevenDyadicLocalSquares.fR
local notation "t" => AdjoinRoot.of ElevenDyadicLocalSquares.fR ElevenDyadicLocalSquares.tR
local notation "ι" => algebraMap O k
local notation "χ" => ElevenDyadicLocalSquares.localCharacter
local notation "F" => branchPolynomial (embed elevenCurveConstant)

/-- B54's character on integral chart coordinates. -/
noncomputable def chartCharacter (r s : O) : Fin 27 → ZMod 2 :=
  (χ (squareClass E (Units.mk0 (phi (ι r) (ι s)) (phi_ne_zero _ _)))).toAdd

private theorem integral_character_congr {a a' : A} (hunit : ¬ b ∣ a')
    (h : b^11 ∣ a-a') (ha : algebraMap A E a ≠ 0) (ha' : algebraMap A E a' ≠ 0) :
    χ (squareClass E (Units.mk0 (algebraMap A E a) ha)) =
      χ (squareClass E (Units.mk0 (algebraMap A E a') ha')) := by
  have H := ElevenDyadicLocalSquares.hypA
  obtain ⟨e,f,σ,hσ,hd⟩ := exists_unit_coord H a' hunit
  have hc : IsCoord b t a' 0 e f := ⟨a', by simp, hunit, σ, hσ, hd⟩
  have hc' := coord_congr H hc (by simpa using h)
  simp only [ElevenDyadicLocalSquares.localCharacter_mk, ElevenDyadicLocalSquares.localChi,
    chi_algebraMap H (hc'.ne_zero H), chi_algebraMap H (hc.ne_zero H),
    chiA_spec H (hc'.ne_zero H) hc', chiA_spec H (hc.ne_zero H) hc]

private theorem numerator_prime_to_b (r s : O) : ¬ b ∣ integralNumerator r s := by
  let ψ := ElevenDyadicLocalSquares.psi
  have hb : ψ b = 0 := AdjoinRoot.lift_root _
  have h₂ : (2 : ElevenGoodReduction.ResidueField) = 0 := CharP.cast_eq_zero _ 2
  have h₂₅ : (25 : ElevenGoodReduction.ResidueField) = 1 := by linear_combination 12*h₂
  have hred : ψ (integralNumerator r s) = 1 := by
    rw [integralNumerator, map_numerator, hb]
    simp [numerator, h₂₅]
  rintro ⟨a,ha⟩
  rw [ha, map_mul, hb, zero_mul] at hred
  exact zero_ne_one hred

/-- The two integral chart coordinates modulo four determine the entire dyadic character. -/
theorem chartCharacter_congr {r s r' s' : O} (hr : (4:O) ∣ r-r') (hs : (4:O) ∣ s-s') :
    chartCharacter r s = chartCharacter r' s' := by
  unfold chartCharacter
  rw [← squareClass_integralNumerator r s, ← squareClass_integralNumerator r' s']
  apply congrArg Multiplicative.toAdd
  exact integral_character_congr (numerator_prime_to_b _ _)
    ((pow_dvd_pow b (by decide : 11 ≤ 12)).trans (integralNumerator_congr_four hr hs)) _ _

private theorem label_A : chartCharacter (2*coefficient) 0 = targetA := by
  unfold chartCharacter
  rw [← squareClass_integralNumerator]
  simpa only [integralNumerator_A, Matrix.cons_val_zero] using
    ElevenDyadicLocalSquares.localCharacter_chart (0 : Fin 2)

private theorem label_B : chartCharacter (2*coefficient) (2*coefficient^2) = targetB := by
  unfold chartCharacter
  rw [← squareClass_integralNumerator]
  simpa only [integralNumerator_B, Matrix.cons_val_one, Matrix.cons_val_zero] using
    ElevenDyadicLocalSquares.localCharacter_chart (1 : Fin 2)

/-- A shallow disk has character A. -/
theorem chartCharacter_shallow (r : O) (hr : (4:O) ∣ r-2*coefficient) :
    chartCharacter r 0 = targetA :=
  (chartCharacter_congr hr (by simp)).trans label_A

/-- Every integral coordinate pair at level one has character B. -/
theorem chartCharacter_level_one {e : O × O} (he : e ∈ SCoord coefficient 1) :
    chartCharacter e.1 e.2 = targetB :=
  (chartCharacter_congr he.1 he.2).trans label_B

/-- Any compatible Mumford ordinate above the shallow coordinates gives the A character. -/
theorem chartClass_shallow (r : O) (hr : (4:O) ∣ r-2*coefficient) (v : k[X])
    (P₀ : ClassGroup (CoordinateRing (embed elevenCurveConstant)))
    (hv : chartU (ι r) 0 ∣ F-v^2) :
    (χ (elevenLocalKummer (chartClass (ι r) 0 v P₀))).toAdd = targetA := by
  rw [chartClass_kummer _ _ _ _ hv]
  simpa only [chartCharacter, map_zero] using chartCharacter_shallow r hr

/-- Any compatible Mumford ordinate above the level-one coordinates gives the B character. -/
theorem chartClass_level_one {e : O × O} (he : e ∈ SCoord coefficient 1) (v : k[X])
    (P₀ : ClassGroup (CoordinateRing (embed elevenCurveConstant)))
    (hv : chartU (ι e.1) (ι e.2) ∣ F-v^2) :
    (χ (elevenLocalKummer (chartClass (ι e.1) (ι e.2) v P₀))).toAdd = targetB := by
  rw [chartClass_kummer _ _ _ _ hv]
  exact chartCharacter_level_one he

/-- The shallow disk character follows directly for the localized global divisor. -/
theorem localized_disk_shallow (u : ElevenRealField) (z : ℚ) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = u^5-1)
    (hz : z ≠ 0) (r : O) (hx : ι r = embed u - 1) (hr : (4:O) ∣ r-2*coefficient) :
    (χ (elevenLocalKummer (elevenLocalize (ElevenDiskKummer.diskDivisor u z h)))).toAdd = targetA := by
  rw [ElevenChartPoints.elevenLocalKummer_disk_eq_phi u z hd h hz, ← hx]
  simpa only [chartCharacter, map_zero] using chartCharacter_shallow r hr

end Proofs.Beal.ElevenChartCharacters
