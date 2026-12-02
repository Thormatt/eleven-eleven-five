module

public import Proofs.Beal.ElevenKernelNorm

/-! # Dyadic characters of supported classes in the degree-25 field

A homomorphism into 27 binary characters is determined on the supported
square classes by its values on the 22 B35 representatives, assuming class
number one. Matching these columns to the dyadic matrix excludes its two disk
targets. Matching them also detects every class of square relative norm.
Applying these results to a geometric descent requires constructing the
localization characters and identifying the two geometric targets.
-/

@[expose] public section

namespace Proofs.Beal.ElevenDyadicDescent

open NumberField ElevenSelmerUnits ElevenCharacterTable ElevenDyadicMatrix Matrix

/-- Every supported square class is represented by a binary product of the 22 explicit units. -/
def RepresentativesSpan : Prop :=
  ∀ (x : ElevenSelmerFieldˣ), squareClass _ x ∈ Supported elevenSelmerSupport →
    ∃ (e : Fin 22 → ZMod 2) (y : ElevenSelmerFieldˣ), x = squareWord classRepresentative e * y^2

variable (χ : ElevenSelmerFieldˣ →* Multiplicative (Fin 27 → ZMod 2))
    (hcols : ∀ j, (χ (classRepresentative j)).toAdd = fun i ↦ localization i j)

include hcols

private theorem word_image (e : Fin 22 → ZMod 2) :
    (χ (squareWord classRepresentative e)).toAdd = localization *ᵥ e := by
  funext i
  simp only [squareWord, map_prod, map_pow, toAdd_prod,
    toAdd_pow, Finset.sum_apply, hcols, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change (e j).val • localization i j = localization i j * e j
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

private theorem supported_image (hspan : RepresentativesSpan)
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported elevenSelmerSupport) :
    ∃ (e : Fin 22 → ZMod 2) (y : ElevenSelmerFieldˣ),
      x = squareWord classRepresentative e * y ^ 2 ∧ (χ x).toAdd = localization *ᵥ e := by
  obtain ⟨e, y, hw⟩ := hspan x hx
  refine ⟨e, y, hw, ?_⟩
  rw [hw, map_mul, map_pow, toAdd_mul, toAdd_pow,
    word_image χ hcols]
  funext i
  simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]

/-- No supported global square class has either dyadic disk's prescribed character vector. -/
theorem supported_targets_excluded_of_span (hspan : RepresentativesSpan)
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported elevenSelmerSupport) :
    (χ x).toAdd ≠ targetA ∧ (χ x).toAdd ≠ targetB := by
  obtain ⟨e, _, _, he⟩ := supported_image χ hcols hspan x hx
  rw [he]
  exact targets_excluded e

/-- Trivial dyadic characters detect global squares on the supported relative-norm kernel. -/
theorem supported_square_of_zero_and_norm_of_span
    (hspan : RepresentativesSpan)
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported elevenSelmerSupport)
    (hnorm : IsSquare (Algebra.norm ElevenRealField (x : ElevenSelmerField)))
    (hzero : (χ x).toAdd = 0) : IsSquare x := by
  obtain ⟨e, y, hw, he⟩ := supported_image χ hcols hspan x hx
  rcases (localization_zero_iff e).mp (he.symm.trans hzero) with rfl | rfl
  · exact (isSquare_iff_exists_sq _).mpr ⟨y, by simpa [squareWord] using hw⟩
  · exfalso
    apply ElevenKernelNorm.kernelElement_relativeNorm_not_square
    change IsSquare (Algebra.norm ElevenRealField
      (squareWord classRepresentative kernelWord : ElevenSelmerField))
    have hword : squareWord classRepresentative kernelWord = x * (y⁻¹) ^ 2 := by
      rw [hw, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
    rw [hword, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    exact hnorm.mul (IsSquare.sq _)

theorem supported_targets_excluded (hcl : classNumber ElevenSelmerField = 1)
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported elevenSelmerSupport) :
    (χ x).toAdd ≠ targetA ∧ (χ x).toAdd ≠ targetB :=
  supported_targets_excluded_of_span χ hcols (classRepresentatives_span hcl) x hx

theorem supported_square_of_zero_and_norm (hcl : classNumber ElevenSelmerField = 1)
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported elevenSelmerSupport)
    (hnorm : IsSquare (Algebra.norm ElevenRealField (x : ElevenSelmerField)))
    (hzero : (χ x).toAdd = 0) : IsSquare x :=
  supported_square_of_zero_and_norm_of_span χ hcols (classRepresentatives_span hcl) x hx hnorm hzero

end Proofs.Beal.ElevenDyadicDescent
