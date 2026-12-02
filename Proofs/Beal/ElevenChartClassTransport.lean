module

public import Proofs.Beal.ElevenChartIdealIdentity
public import Proofs.Beal.ElevenChartGraphs
import Mathlib.Tactic.ComputeDegree

/-! # Transport of doubling for normalized chart classes

A single lifted sheet in the quotient by the norm determines the input,
center and output graph ideals by reduction at their abscissa polynomials.
The squared-class identity therefore needs no choices of nonzero ideals.
-/

@[expose] public section

namespace Proofs.Beal.ElevenChartClassTransport

open Ideal ElevenChartIdealIdentity
open scoped nonZeroDivisors

variable {D R : Type*} [CommRing D] [CommRing R]

theorem ne_bot_of_base_mem (F h : D) (hh : h ≠ 0) (I : Ideal (ChartRing F))
    (hm : algebraMap D (ChartRing F) h ∈ I) : I ≠ ⊥ := by
  intro he
  rw [he] at hm
  have hz : algebraMap D (ChartRing F) h = 0 := hm
  exact hh (congrArg QuadraticAlgebra.re hz)

/-- Nonzero graph ideal (h,W−r), indexed by its actual polynomial generators. -/
def graphNonzero (F h r : D) [IsDomain (ChartRing F)] (hh : h ≠ 0) :
    (Ideal (ChartRing F))⁰ :=
  ⟨span {algebraMap D (ChartRing F) h, QuadraticAlgebra.omega - algebraMap D _ r},
    mem_nonZeroDivisors_iff_ne_zero.mpr <| ne_bot_of_base_mem F h hh _ <| subset_span (by simp)⟩

private def negativeSheet (φ : D →+* R) (F h : D) [IsDomain (ChartRing F)]
    (w : R) (hw : w^2+w=φ F) (hh : h ≠ 0) : (Ideal (ChartRing F))⁰ :=
  ⟨minusIdeal (splitMap φ F w hw) (φ h), mem_nonZeroDivisors_iff_ne_zero.mpr <|
    ne_bot_of_base_mem F h hh _ (by simp [minusIdeal, Ideal.mem_comap])⟩

/-- An arbitrary representative of each positive branch ordinate is sufficient. -/
theorem good_graph_doubling [IsDomain D] (φ : D →+* R) (hφ : Function.Surjective φ)
    (F u s v : D) [IsDedekindDomain (ChartRing F)] (w : R) (hw : w^2+w = φ F)
    (hsep : IsUnit (2*w+1)) (g : ChartRing F) (hu : u ≠ 0) (hs : s ≠ 0) (hv : v ≠ 0)
    (hn : g.norm = u^2*s^2*v) (hk : RingHom.ker φ = span {g.norm})
    (hplus : span {((splitMap φ F w hw) g).1} = span {(φ u)^2})
    (rU rP rV : D)
    (hrU : φ u ∣ w-φ rU) (hrP : φ s ∣ w-φ rP) (hrV : φ v ∣ w-φ rV) :
    (ClassGroup.mk0 (graphNonzero F u rU hu) / (ClassGroup.mk0 (graphNonzero F s rP hs))^2)^2 =
      ClassGroup.mk0 (graphNonzero F v rV hv) / (ClassGroup.mk0 (graphNonzero F s rP hs))^2 := by
  have hg : g ≠ 0 := by
    rintro rfl
    rw [QuadraticAlgebra.norm_zero] at hn
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hs)) hv) hn.symm
  have hu' : u ∣ g.norm := ⟨u*s^2*v, by rw [hn]; ring⟩
  have hs' : s ∣ g.norm := ⟨u^2*s*v, by rw [hn]; ring⟩
  have hv' : v ∣ g.norm := ⟨u^2*s^2, by rw [hn]; ring⟩
  exact chart_class_doubling_one_sheet φ hφ F u s v w hw hsep g hg hu hn hk hplus
    (graphNonzero F u rU hu) (graphNonzero F s rP hs) (negativeSheet φ F s w hw hs)
    (graphNonzero F v rV hv) (negativeSheet φ F v w hw hv)
    (plusIdeal_eq_graph φ hφ F _ u rU w hw hk hu' hrU).symm
    (plusIdeal_eq_graph φ hφ F _ s rP w hw hk hs' hrP).symm rfl
    (plusIdeal_eq_graph φ hφ F _ v rV w hw hk hv' hrV).symm rfl

open Polynomial ElevenChartModel ElevenChartKummer ElevenChartPoints
open ElevenChartGraphs (goodU monicV normalizedClass map_normalizedClass)

local notation "k" => ElevenDyadicCompletion.LocalField

/-- The quotient containing the interpolation function's lifted branch. -/
def NormQuotient (g : GoodRing) := k[X] ⧸ span {g.norm}

noncomputable instance (g : GoodRing) : CommRing (NormQuotient g) :=
  inferInstanceAs (CommRing (k[X] ⧸ span {g.norm}))

noncomputable def normReduction (g : GoodRing) : k[X] →+* NormQuotient g :=
  Ideal.Quotient.mk (span {g.norm})

private theorem normReduction_surjective (g : GoodRing) : Function.Surjective (normReduction g) :=
  Ideal.Quotient.mk_surjective

private theorem normReduction_ker (g : GoodRing) : RingHom.ker (normReduction g) = span {g.norm} :=
  Ideal.mk_ker

private theorem goodU_ne (e₁ e₂ : k) : goodU e₁ e₂ ≠ 0 := by
  have hm : (goodU e₁ e₂).Monic := by
    unfold goodU
    monicity <;> norm_num
  exact hm.ne_zero

/-- A lifted positive branch, its graph representatives and the first-sheet
interpolation identity give the squared-class equality on the actual monic
dyadic chart. The input and output abscissa polynomials may share roots. -/
theorem chartClass_sq_of_first_sheet (e₁ e₂ d₁ d₂ : k) (rU rV : k[X]) (g : GoodRing)
    (w : NormQuotient g) (hw : w^2+w = normReduction g goodPolynomial)
    (hsep : IsUnit (2*w+1))
    (hn : g.norm = goodU e₁ e₂ ^ 2 * X^2 * goodU d₁ d₂)
    (hplus : span {((splitMap (normReduction g) goodPolynomial w hw) g).1} =
      span {(normReduction g (goodU e₁ e₂))^2})
    (hU : normReduction g (goodU e₁ e₂) ∣ w - normReduction g rU)
    (hP : normReduction g X ∣ w)
    (hV : normReduction g (goodU d₁ d₂) ∣ w - normReduction g rV) :
    (chartClass e₁ e₂ (monicV rU) centerClass)^2 = chartClass d₁ d₂ (monicV rV) centerClass := by
  have hgood := good_graph_doubling (normReduction g) (normReduction_surjective g)
    goodPolynomial (goodU e₁ e₂) X (goodU d₁ d₂) w hw hsep g
    (goodU_ne e₁ e₂) X_ne_zero (goodU_ne d₁ d₂) hn (normReduction_ker g) hplus rU 0 rV hU
    (by simpa only [map_zero, sub_zero] using hP) hV
  have heq (h r : k[X]) (hh : h ≠ 0) :
      graphNonzero goodPolynomial h r hh = ElevenChartGraphs.graphNonzero h r := Subtype.ext rfl
  have hncl : (normalizedClass e₁ e₂ rU)^2 = normalizedClass d₁ d₂ rV := by
    simpa only [normalizedClass, heq] using hgood
  have hmap := congrArg (ClassGroup.map toMonic.toRingHom
    (show Function.Injective toMonic.toRingHom from toMonic.injective)) hncl
  simpa only [map_pow, map_normalizedClass] using hmap

/-- Polynomial form for a lifted Hensel root. A unit multiple of the square
of the input abscissa in the first sheet gives the actual doubled chart class. -/
theorem chartClass_sq_of_interpolation (e₁ e₂ d₁ d₂ : k) (rU rV W : k[X]) (g : GoodRing)
    (hW : g.norm ∣ W^2 + W - goodPolynomial) (hsep : IsUnit (2*normReduction g W+1))
    (hn : g.norm = goodU e₁ e₂ ^ 2 * X^2 * goodU d₁ d₂)
    (hfirst : ∃ a : NormQuotient g, IsUnit a ∧
      normReduction g g.re + normReduction g g.im * normReduction g W =
        (normReduction g (goodU e₁ e₂))^2 * a)
    (hU : goodU e₁ e₂ ∣ W-rU) (hP : X ∣ W) (hV : goodU d₁ d₂ ∣ W-rV) :
    (chartClass e₁ e₂ (monicV rU) centerClass)^2 = chartClass d₁ d₂ (monicV rV) centerClass := by
  have hw : (normReduction g W)^2 + normReduction g W = normReduction g goodPolynomial := by
    apply sub_eq_zero.mp
    rw [← map_pow, ← map_add, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hW)
  apply chartClass_sq_of_first_sheet _ _ _ _ _ _ g (normReduction g W) hw hsep hn
  · obtain ⟨a,ha,he⟩ := hfirst
    change span {normReduction g g.re + normReduction g g.im * normReduction g W} = _
    rw [he]
    exact Ideal.span_singleton_mul_right_unit ha _
  · simpa only [map_sub] using _root_.map_dvd (normReduction g) hU
  · exact _root_.map_dvd (normReduction g) hP
  · simpa only [map_sub] using _root_.map_dvd (normReduction g) hV

end Proofs.Beal.ElevenChartClassTransport
