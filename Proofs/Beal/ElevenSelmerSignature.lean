module

public import Proofs.Beal.ElevenSelmerField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Signature of the degree-25 descent field

The defining equation b⁵ = d has exactly one real solution for every real
image of d. Restriction therefore identifies the real embeddings of the
descent field with those of the totally real quintic base.
-/

@[expose] public section

namespace Proofs.Beal

open NumberField NumberField.InfinitePlace Polynomial

/-- A complex embedding fixed by conjugation is an embedding into the real numbers. -/
noncomputable def realComplexEmbeddingEquiv (K : Type*) [Field K] :
    {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} ≃ (K →+* ℝ) where
  toFun φ := φ.property.embedding
  invFun σ := ⟨Complex.ofRealHom.comp σ, by
    apply ComplexEmbedding.isReal_iff.mpr
    ext1 x
    change starRingEnd ℂ (σ x : ℂ) = (σ x : ℂ)
    simp⟩
  left_inv φ := Subtype.ext (RingHom.ext φ.property.coe_embedding_apply)
  right_inv σ := by ext1 x; rfl

/-- Restriction of real embeddings from the Selmer field to the quintic base. -/
noncomputable def elevenSelmer_realEmbeddingEquiv :
    (ElevenSelmerField →+* ℝ) ≃ (ElevenRealField →+* ℝ) := by
  let restrict (σ : ElevenSelmerField →+* ℝ) := σ.comp (AdjoinRoot.of elevenSelmerPolynomial)
  apply Equiv.ofBijective restrict
  constructor
  · intro φ ψ h
    apply AdjoinRoot.ringHom_ext h
    apply (show Odd 5 from by decide).pow_injective
    change (φ elevenSelmerGenerator)^5 = (ψ elevenSelmerGenerator)^5
    rw [← map_pow, ← map_pow, elevenSelmerGenerator_pow]
    exact RingHom.congr_fun h _
  · intro σ
    obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_odd
      (σ (elevenRadicand realTraceElement)) (by decide : Odd 5)
    have heval : elevenSelmerPolynomial.eval₂ σ r = 0 := by
      simp only [elevenSelmerPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hr, sub_self]
    exact ⟨AdjoinRoot.lift σ r heval, AdjoinRoot.lift_comp_of heval⟩

theorem elevenSelmer_nrRealPlaces : nrRealPlaces ElevenSelmerField = 5 := by
  classical
  have h : nrRealPlaces ElevenSelmerField = nrRealPlaces ElevenRealField := by
    rw [← card_real_embeddings, ← card_real_embeddings]
    exact Fintype.card_congr (((realComplexEmbeddingEquiv ElevenSelmerField).trans
      elevenSelmer_realEmbeddingEquiv).trans (realComplexEmbeddingEquiv ElevenRealField).symm)
  rw [h, ← IsTotallyReal.finrank, elevenRealField_finrank]

theorem elevenSelmer_nrComplexPlaces : nrComplexPlaces ElevenSelmerField = 10 := by
  have h := card_add_two_mul_card_eq_rank ElevenSelmerField
  rw [elevenSelmer_nrRealPlaces, elevenSelmerField_finrank] at h
  omega

end Proofs.Beal
