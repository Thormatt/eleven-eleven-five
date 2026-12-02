module

public import Proofs.Beal.ElevenDyadicDescent
public import Proofs.Beal.ElevenMumfordSupport
public import Proofs.Beal.ElevenKummerNorm

/-! # Dyadic characters on the actual affine class group

A homomorphism from the descent field's units to 27 binary coordinates
descends to square classes. Its composite with the Kummer homomorphism
detects divisibility by two and excludes both certified disk vectors when
the field has class number one and the character values match the 22 columns.
-/

@[expose] public section

namespace Proofs.Beal.ElevenKummerCharacters

open NumberField ElevenAffineRing ElevenSelmerUnits ElevenCharacterTable ElevenDyadicMatrix
open ElevenDyadicDescent ElevenKummerHom ElevenKummerExact ElevenKummerNorm ElevenMumfordSupport

local notation "L" => ElevenSelmerField
local notation "A" => CoordinateRing elevenCurveConstant
local notation "D" => Multiplicative (Fin 27 → ZMod 2)

variable (χ : Lˣ →* D)

/-- Binary characters of field units descend canonically to their square classes. -/
noncomputable def squareClassCharacters : SquareClass L →* D :=
  QuotientGroup.lift _ χ (by
    rintro _ ⟨u,rfl⟩
    change χ (u^2) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    funext i
    simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide])

@[simp] theorem squareClassCharacters_mk (z : Lˣ) :
    squareClassCharacters χ (squareClass L z) = χ z := rfl

/-- The induced character homomorphism on the actual affine ideal class group. -/
noncomputable def classCharacters : ClassGroup A →* D :=
  (squareClassCharacters χ).comp elevenKummerHom

private theorem image_representative (M : ClassGroup A) :
    ∃ z : Lˣ, squareClass L z = elevenKummerHom M ∧
      squareClass L z ∈ Supported elevenSelmerSupport ∧ classCharacters χ M = χ z := by
  obtain ⟨z,hz⟩ := (QuotientGroup.mk'_surjective _) (elevenKummerHom M)
  change squareClass L z = elevenKummerHom M at hz
  refine ⟨z,hz,hz.symm ▸ elevenKummerHom_supported M, ?_⟩
  change squareClassCharacters χ (elevenKummerHom M) = _
  rw [← hz, squareClassCharacters_mk]

variable (hcols : ∀ j, (χ (classRepresentative j)).toAdd = fun i ↦ localization i j)
    (hspan : RepresentativesSpan)

include hcols hspan

/-- An affine ideal class has zero character vector exactly when it is a square in the class group. -/
theorem classCharacters_zero_iff_isSquare_of_span (M : ClassGroup A) :
    (classCharacters χ M).toAdd = 0 ↔ IsSquare M := by
  rw [← elevenKummerHom_eq_one_iff_isSquare]
  constructor
  · intro hzero
    obtain ⟨z,hz,hs,hval⟩ := image_representative χ M
    rw [hval] at hzero
    obtain ⟨y,hy⟩ := (supported_square_of_zero_and_norm_of_span χ hcols hspan z hs
      (isSquare_norm_of_representative M z hz) hzero).exists_sq
    rw [← hz, hy]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨y,rfl⟩
  · intro hM
    change (squareClassCharacters χ (elevenKummerHom M)).toAdd = 0
    rw [hM, map_one]
    rfl

/-- Neither certified disk vector occurs on a global affine ideal class. -/
theorem classCharacters_targets_excluded_of_span (M : ClassGroup A) :
    (classCharacters χ M).toAdd ≠ targetA ∧ (classCharacters χ M).toAdd ≠ targetB := by
  obtain ⟨z,_,hs,hval⟩ := image_representative χ M
  rw [hval]
  exact supported_targets_excluded_of_span χ hcols hspan z hs

omit hspan

theorem classCharacters_zero_iff_isSquare (hcl : classNumber L = 1) (M : ClassGroup A) :
    (classCharacters χ M).toAdd = 0 ↔ IsSquare M :=
  classCharacters_zero_iff_isSquare_of_span χ hcols (classRepresentatives_span hcl) M

theorem classCharacters_targets_excluded (hcl : classNumber L = 1) (M : ClassGroup A) :
    (classCharacters χ M).toAdd ≠ targetA ∧ (classCharacters χ M).toAdd ≠ targetB :=
  classCharacters_targets_excluded_of_span χ hcols (classRepresentatives_span hcl) M

end Proofs.Beal.ElevenKummerCharacters
