module

public import Proofs.Beal.ElevenChartDoubling
public import Proofs.Beal.ElevenChartClassTransport

/-! # Squaring the Hensel chart in the local curve class group

The integral interpolation function maps to a function on the good model.
Reducing it modulo its norm carries the integral Hensel branch into the two
sheets used by the ideal-class calculation, including at repeated roots.
-/

@[expose] public section

namespace Proofs.Beal.ElevenChartActualSquare

open Polynomial ElevenChartDoubling ElevenChartModel ElevenChartClassTransport
open ElevenChartGraphs (goodU monicV)
open ElevenChartKummer (pi chartClass)
open ElevenChartPoints (centerClass)

local notation "O" => ElevenDyadicCompletion.Ring
local notation "k" => ElevenDyadicCompletion.LocalField
local notation "ι" => algebraMap O k

theorem map_piO : ι piO = pi := by
  rw [piO_eq]
  exact (ElevenDyadicCompletion.embed_integral (2-elevenRealTrace)).symm

/-- The Hensel quintic is the good-model defining polynomial over the local field. -/
theorem map_elevenF : elevenF.map ι = goodPolynomial := by
  have h := congrArg (Polynomial.mapRingHom ι) pi_mul_elevenF
  change (C piO * elevenF).map ι = ((1 + X)^5-1 : O[X]).map ι at h
  simp only [Polynomial.map_mul, map_C, map_piO, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_one, map_X] at h
  unfold goodPolynomial
  rw [← h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ pi_ne_zero, C_1, one_mul]

theorem map_chartU (e₁ e₂ : O) : (chartU e₁ e₂).map ι = goodU (ι e₁) (ι e₂) := by
  simp [chartU, goodU]

/-- The chosen good-model Hensel graph, transported to the monic ordinate. -/
noncomputable def chartOrdinate (e : O × O) : k[X] :=
  monicV ((omega elevenF e.1 e.2).map ι)

/-- Normalized local divisor class of the chosen graph over the integral chart. -/
noncomputable def actualClass (e : O × O) : ClassGroup MonicRing :=
  chartClass (ι e.1) (ι e.2) (chartOrdinate e) centerClass

/-- Interpolation function with good-model coordinates A,B. -/
noncomputable def chartFunction (e : O × O) : GoodRing :=
  ⟨(chartA elevenF e.1 e.2).map ι, (chartB elevenF e.1 e.2).map ι⟩

theorem chartFunction_norm (e : O × O) :
    (chartFunction e).norm = (chartN elevenF e.1 e.2).map ι := by
  rw [QuadraticAlgebra.norm_def]
  simp only [chartFunction, chartN, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_elevenF]
  ring

theorem chartFunction_norm_factors (e : O × O) (h₁ : 2 ∣ e.1) (h₂ : 2 ∣ e.2) :
    (chartFunction e).norm = goodU (ι e.1) (ι e.2)^2 * X^2 *
      goodU (ι (chartDelta₁ elevenF e.1 e.2)) (ι (chartDelta₂ elevenF e.1 e.2)) := by
  rw [chartFunction_norm, eleven_norm_identity h₁ h₂]
  simp only [quartic, Polynomial.map_mul, Polynomial.map_pow, map_chartU, map_X]
  ring

private noncomputable def normMap (e : O × O) :
    AdjoinRoot (chartN elevenF e.1 e.2) →+* NormQuotient (chartFunction e) :=
  Ideal.Quotient.lift _ ((normReduction _).comp (Polynomial.mapRingHom ι)) (by
    intro p hp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
    rw [hq, map_mul]
    have hz : normReduction (chartFunction e) ((chartN elevenF e.1 e.2).map ι) = 0 := by
      rw [← chartFunction_norm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change normReduction _ ((chartN elevenF e.1 e.2).map ι) * _ = 0
    rw [hz, zero_mul])

private theorem normMap_mk (e : O × O) (p : O[X]) :
    normMap e (AdjoinRoot.mk _ p) = normReduction (chartFunction e) (p.map ι) := rfl

/-- On the even chart the explicit integral coordinate map doubles the actual
local divisor class. This also covers repeated roots of the chart abscissas. -/
theorem actualClass_sq (e : O × O) (h₁ : 2 ∣ e.1) (h₂ : 2 ∣ e.2) :
    actualClass e ^ 2 = actualClass
      (chartDelta₁ elevenF e.1 e.2, chartDelta₂ elevenF e.1 e.2) := by
  obtain ⟨W, hroot, hsep, hn, ⟨a, ha, hfirst⟩, hU, hP, hV⟩ :=
    eleven_interpolation_data h₁ h₂
  apply chartClass_sq_of_interpolation _ _ _ _ _ _ (W.map ι) (chartFunction e)
  · simpa only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      map_elevenF, chartFunction_norm] using _root_.map_dvd (Polynomial.mapRingHom ι) hroot
  · simpa only [map_add, map_mul, map_ofNat, map_one, normMap_mk] using hsep.map (normMap e)
  · simpa only [coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow, map_X, map_chartU,
      chartFunction_norm] using congrArg (Polynomial.mapRingHom ι) hn
  · refine ⟨normMap e a, ha.map (normMap e), ?_⟩
    have hA : (chartFunction e).re = (chartA elevenF e.1 e.2).map ι := rfl
    have hB : (chartFunction e).im = (chartB elevenF e.1 e.2).map ι := rfl
    rw [hA, hB]
    have h := congrArg (normMap e) hfirst
    simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, normMap_mk, map_chartU] at h
    exact h
  · simpa only [coe_mapRingHom, map_chartU, Polynomial.map_sub] using
      _root_.map_dvd (Polynomial.mapRingHom ι) hU
  · simpa only [coe_mapRingHom, map_X] using _root_.map_dvd (Polynomial.mapRingHom ι) hP
  · simpa only [coe_mapRingHom, map_chartU, Polynomial.map_sub] using
      _root_.map_dvd (Polynomial.mapRingHom ι) hV

end Proofs.Beal.ElevenChartActualSquare
