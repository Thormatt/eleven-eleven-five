module

public import Proofs.Beal.ElevenSelmerSignature
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The Fourier dual of an embedded fractional ideal

The ordinary Euclidean dot product counts a complex coordinate once. To recover
the field trace, conjugate each complex coordinate of the frequency and double it.
All inner products and covolumes below use Mathlib's native Euclidean normalization.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilIdealDual

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset Module
open scoped Classical ComplexConjugate RealInnerProductSpace nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

/-- The trace is the sum of the real parts at infinite places, with multiplicities. -/
theorem trace_eq_sum_places (x : K) :
    (Algebra.trace ℚ K x : ℝ) = ∑ w : InfinitePlace K, (w.mult : ℝ) * (w.embedding x).re := by
  have ht := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) ℂ (x := x))
  simp only [Complex.re_sum] at ht
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => (φ x).re)
    (fun φ => (φ x).re) (fun _ => rfl)] at ht
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ => (φ x).re)] at ht
  have hf (w : InfinitePlace K) (φ : K →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (φ x).re = (w.embedding x).re := by
    rw [← (mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
  simp_rw [Finset.sum_congr rfl (hf _), Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul] at ht
  simpa using ht

/-- The unscaled mixed embedding as a vector in the real Euclidean space. -/
noncomputable def embed (x : K) : euclidean.mixedSpace K :=
  (euclidean.toMixed K).symm (mixedEmbedding K x)

/-- The frequency associated with an arithmetic trace-dual element. -/
noncomputable def frequency (y : K) : euclidean.mixedSpace K :=
  (euclidean.toMixed K).symm ((mixedEmbedding K y).1, fun w => 2 * conj ((mixedEmbedding K y).2 w))

/-- The Euclidean Fourier pairing with this frequency equals the arithmetic trace pairing. -/
theorem inner_embed_frequency (x y : K) :
    ⟪embed K x, frequency K y⟫ = (Algebra.trace ℚ K (x*y) : ℝ) := by
  rw [trace_eq_sum_places, InfinitePlace.sum_eq_sum_add_sum, WithLp.prod_inner_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun w _ => ?_
    change inner ℝ (embedding_of_isReal w.prop x) (embedding_of_isReal w.prop y) = _
    rw [Real.inner_apply, mult_isReal w, Nat.cast_one, one_mul,
      ← embedding_of_isReal_apply w.prop, Complex.ofReal_re, map_mul]
  · refine sum_congr rfl fun w _ => ?_
    change inner ℝ (w.val.embedding x) (2 * conj (w.val.embedding y)) = _
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mult_isComplex w, map_mul w.val.embedding x y]
    simp [Complex.mul_re]
    ring

/-- The frequencies integral on every point of an actual ideal lattice. -/
def IntegralFrequency (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : euclidean.mixedSpace K) : Prop :=
  ∀ z ∈ mixedEmbedding.idealLattice K I, ∃ n : ℤ, ⟪(euclidean.toMixed K).symm z, u⟫ = n

/-- On embedded field elements, Fourier integrality is exactly membership in the trace-dual ideal. -/
theorem integralFrequency_iff_mem_dual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : K) :
    IntegralFrequency K I (frequency K y) ↔ y ∈ FractionalIdeal.dual ℤ ℚ I.val := by
  rw [FractionalIdeal.mem_dual I.ne_zero]
  constructor
  · intro h x hx
    obtain ⟨n, hn⟩ := h (mixedEmbedding K x) ((mem_idealLattice K I).mpr ⟨x,hx,rfl⟩)
    change ⟪embed K x, frequency K y⟫ = _ at hn
    rw [inner_embed_frequency, mul_comm x y] at hn
    refine ⟨n, ?_⟩
    change (n : ℚ) = Algebra.trace ℚ K (y*x)
    exact_mod_cast hn.symm
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := (mem_idealLattice K I).mp hz
    obtain ⟨n, hn⟩ := h x hx
    change (n : ℚ) = Algebra.trace ℚ K (y*x) at hn
    refine ⟨n, ?_⟩
    change ⟪embed K x, frequency K y⟫ = _
    rw [inner_embed_frequency, mul_comm x y]
    exact_mod_cast hn.symm

/-- Every Euclidean frequency integral on the ideal comes from a trace-dual field element. -/
theorem integralFrequency_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : euclidean.mixedSpace K) :
    IntegralFrequency K I u ↔ ∃ y ∈ FractionalIdeal.dual ℤ ℚ I.val, frequency K y = u := by
  constructor
  · intro h
    let b := basisOfFractionalIdeal K I
    have hm (i) : b i ∈ (I : Set K) :=
      (mem_span_basisOfFractionalIdeal K).mp (Submodule.subset_span (Set.mem_range_self i))
    choose c hc using fun i => h (mixedEmbedding K (b i))
      ((mem_idealLattice K I).mpr ⟨_, hm i, rfl⟩)
    let y := b.traceDual.equivFun.symm fun i => (c i : ℚ)
    have ht (i) : Algebra.trace ℚ K (b i * y) = (c i : ℚ) := by
      rw [mul_comm]
      change (Algebra.traceForm ℚ K y) (b i) = _
      rw [← b.traceDual_repr_apply]
      exact congrFun (b.traceDual.equivFun.apply_symm_apply _) i
    have heq : frequency K y = u := by
      apply InnerProductSpace.ext_inner_left_basis
        ((fractionalIdealLatticeBasis K I).map (euclidean.toMixed K).symm.toLinearEquiv)
      intro i
      change ⟪(euclidean.toMixed K).symm (fractionalIdealLatticeBasis K I i), frequency K y⟫ =
        ⟪(euclidean.toMixed K).symm (fractionalIdealLatticeBasis K I i), u⟫
      rw [fractionalIdealLatticeBasis_apply]
      change ⟪embed K (b i), frequency K y⟫ = _
      rw [inner_embed_frequency, ht, hc]
      norm_num
    exact ⟨y, (integralFrequency_iff_mem_dual K I y).mp (heq ▸ h), heq⟩
  · rintro ⟨y,hy,rfl⟩
    exact (integralFrequency_iff_mem_dual K I y).mpr hy

/-- The arithmetic ideal indexing the dual is the inverse different times the inverse ideal. -/
theorem dual_eq_inv_different_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.dual ℤ ℚ I.val =
      ((differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * I.val⁻¹) := by
  rw [FractionalIdeal.dual_eq_mul_inv, coeIdeal_differentIdeal (K := ℚ), inv_inv]

/-- Native covolume in the actual signature (5,10). -/
theorem eleven_covolume (I : (FractionalIdeal (𝓞 ElevenSelmerField)⁰ ElevenSelmerField)ˣ) :
    ZLattice.covolume (mixedEmbedding.idealLattice ElevenSelmerField I) =
      (FractionalIdeal.absNorm I.val : ℝ) * (2⁻¹ : ℝ)^10 * Real.sqrt |(discr ElevenSelmerField : ℝ)| := by
  rw [mixedEmbedding.covolume_idealLattice, elevenSelmer_nrComplexPlaces]

end Proofs.Beal.ElevenWeilIdealDual
