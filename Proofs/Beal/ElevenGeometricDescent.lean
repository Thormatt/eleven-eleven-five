module

public import Proofs.Beal.ElevenCurveLocalization
public import Proofs.Beal.ElevenKummerCharacters
public import Proofs.Beal.ElevenDiskKummer
public import Proofs.Beal.ElevenResidualCurve

/-! # Residual descent on the global and dyadic affine class groups

Localization commutes with the Kummer homomorphism. If a global divisor's
local halves have the three listed character vectors, the two excluded
vectors cannot occur on the localization of a global half. A zero character
then produces another global half. Finite dyadic halving depth rules out such
a divisor at a nonzero disk parameter.
-/

@[expose] public section

namespace Proofs.Beal.ElevenGeometricDescent

open NumberField ElevenAffineRing ElevenSelmerUnits ElevenDyadicCompletion
  ElevenCurveLocalization ElevenKummerHom ElevenKummerCharacters ElevenDyadicMatrix
  ElevenCharacterTable ElevenDiskKummer

local notation "G" => ClassGroup (CoordinateRing elevenCurveConstant)
local notation "J" => ClassGroup (CoordinateRing (embed elevenCurveConstant))
local notation "V" => Multiplicative (Fin 27 → ZMod 2)

variable (χ : SquareClass LocalBranchField →* V)

/-- Restriction of the local square-class characters to units of the global descent field. -/
noncomputable def restrictedCharacters : ElevenSelmerFieldˣ →* V :=
  (χ.comp (mapSquareClass (restrictSelmer embed))).comp (squareClass ElevenSelmerField)

/-- Computing the character after extending the divisor agrees with its global character. -/
theorem characters_commute (D : G) :
    classCharacters (restrictedCharacters χ) D = χ (elevenLocalKummer (elevenLocalize D)) := by
  change squareClassCharacters (restrictedCharacters χ) (elevenKummerHom D) = _
  rw [← dyadic_kummer_commutes]
  obtain ⟨z,hz⟩ := (QuotientGroup.mk'_surjective _) (elevenKummerHom D)
  change squareClass ElevenSelmerField z = elevenKummerHom D at hz
  rw [← hz, squareClassCharacters_mk]
  rfl

/-- Every dyadic half of every depth has one of the three disk character vectors. -/
def HalvesListed (D : J) : Prop :=
  ∀ (n : ℕ) (P : J), P^(2^n : ℕ) = D →
    (χ (elevenLocalKummer P)).toAdd = 0 ∨
    (χ (elevenLocalKummer P)).toAdd = targetA ∨
    (χ (elevenLocalKummer P)).toAdd = targetB

/-- A power of two for which the local divisor has no preimage under multiplication by that power. -/
def FiniteHalvingDepth (D : J) : Prop :=
  ∃ n : ℕ, ∀ P : J, P^(2^n : ℕ) ≠ D

variable (hcols : ∀ j, (restrictedCharacters χ (classRepresentative j)).toAdd =
    fun i ↦ localization i j) (hspan : ElevenDyadicDescent.RepresentativesSpan)

include hcols hspan

/-- The three-vector condition on a global divisor is incompatible with finite local halving depth. -/
theorem contradicts_finite_depth_of_span (D : G) (halves : HalvesListed χ (elevenLocalize D))
    (depth : FiniteHalvingDepth (elevenLocalize D)) : False := by
  have global_halves (n : ℕ) : ∃ Q : G, Q^(2^n : ℕ) = D := by
    induction n with
    | zero => exact ⟨D, by simp⟩
    | succ n ih =>
      obtain ⟨Q,hQ⟩ := ih
      have hl : (elevenLocalize Q)^(2^n : ℕ) = elevenLocalize D := by rw [← map_pow, hQ]
      have hc := halves n (elevenLocalize Q) hl
      rw [← characters_commute] at hc
      obtain ⟨hA,hB⟩ := classCharacters_targets_excluded_of_span (restrictedCharacters χ) hcols hspan Q
      have hzero := hc.resolve_right (fun h ↦ h.elim hA hB)
      obtain ⟨P,hP⟩ := ((classCharacters_zero_iff_isSquare_of_span (restrictedCharacters χ) hcols hspan Q).mp
        hzero).exists_sq
      exact ⟨P, by rw [pow_succ', pow_mul, ← hP, hQ]⟩
  obtain ⟨n,hn⟩ := depth
  obtain ⟨Q,hQ⟩ := global_halves n
  exact hn (elevenLocalize Q) (by rw [← map_pow, hQ])

omit hspan

theorem contradicts_finite_depth (hcl : classNumber ElevenSelmerField = 1) (D : G)
    (halves : HalvesListed χ (elevenLocalize D)) (depth : FiniteHalvingDepth (elevenLocalize D)) : False :=
  contradicts_finite_depth_of_span χ hcols (classRepresentatives_span hcl) D halves depth

include hspan

/-- The residual divisibility follows from the two local disk obligations, the 22
character columns, and generation of the supported square classes. -/
theorem eleven_residual_of_geometric_descent_of_span
    (disk : ∀ (u : ElevenRealField) (z : ℚ), ¬ 2 ∣ z.den →
      ∀ h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) =
        u^5-1, z ≠ 0 →
      HalvesListed χ (elevenLocalize (diskDivisor u z h)) ∧
        FiniteHalvingDepth (elevenLocalize (diskDivisor u z h)))
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b := by
  apply eleven_residual_of_disk_points _ a b c h h10
  intro u z hd he
  by_contra hz
  obtain ⟨halves,depth⟩ := disk u z hd he hz
  exact contradicts_finite_depth_of_span χ hcols hspan (diskDivisor u z he) halves depth

omit hspan

variable (hcl : classNumber ElevenSelmerField = 1)
include hcl

/-- The residual divisibility follows from the two local disk obligations, the 22
character columns, and class number one of the degree-25 field. -/
theorem eleven_residual_of_geometric_descent
    (disk : ∀ (u : ElevenRealField) (z : ℚ), ¬ 2 ∣ z.den →
      ∀ h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) =
        u^5-1, z ≠ 0 →
      HalvesListed χ (elevenLocalize (diskDivisor u z h)) ∧
        FiniteHalvingDepth (elevenLocalize (diskDivisor u z h)))
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  eleven_residual_of_geometric_descent_of_span χ hcols (classRepresentatives_span hcl)
    disk a b c h h10

end Proofs.Beal.ElevenGeometricDescent
