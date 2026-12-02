module

public import Proofs.Beal.ElevenWeilKernel
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! # Four continuous derivatives of the compact cosine-squared autocorrelation -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilTestSmooth

open Real Set MeasureTheory Filter ElevenWeilKernel ElevenWeilAutocorrelation
open scoped Topology

/-- The autocorrelation of the B15 bump is even. -/
theorem normalizedKernel_neg (x : ℝ) : normalizedKernel (-x) = normalizedKernel x := by
  unfold normalizedKernel
  congr 1
  simpa [autocorrelation, mul_comm] using
    (integral_add_right_eq_self (fun y : ℝ => bump y * bump (y + -x)) x (μ := volume)).symm

theorem scaledKernel_even (B : ℝ) : Function.Even (scaledKernel B) := by
  intro x
  simpa only [scaledKernel, neg_div] using normalizedKernel_neg (x/B)

private def joinAt (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ a then f x else g x

private theorem join_hasDeriv {a : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (he : f a = g a) (he' : f' a = g' a) (x : ℝ) :
    HasDerivAt (joinAt a f g) (joinAt a f' g' x) x := by
  rcases lt_trichotomy x a with hl | heq | hr
  · rw [joinAt, ite_eq_left hl.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with y hy
    exact ite_eq_left (le_of_lt (show y < a from hy))
  · subst x
    rw [joinAt, ite_eq_left le_rfl]
    have hL : HasDerivWithinAt (joinAt a f g) (f' a) (Iic a) a :=
      (hf a).hasDerivWithinAt.congr (fun _ hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt (joinAt a f g) (f' a) (Ici a) a := by
      rw [he']
      apply (hg a).hasDerivWithinAt.congr
      · intro y hy
        rcases (show a ≤ y from hy).eq_or_lt with rfl | h
        · simpa [joinAt] using he
        · exact ite_eq_right h.not_ge
      · simpa [joinAt] using he
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · rw [joinAt, ite_eq_right hr.not_ge]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact ite_eq_right (not_le_of_gt (show a < y from hy))

/-- A fourth-order jet, with its derivative equations and continuous top coefficient. -/
private structure Jet where
  v : Fin 5 → ℝ → ℝ
  d (i : Fin 4) (x : ℝ) : HasDerivAt (v i.castSucc) (v i.succ x) x
  top : Continuous (v 4)

private def Jet.join (a : ℝ) (L R : Jet) (h : ∀ i, L.v i a = R.v i a) : Jet where
  v i := joinAt a (L.v i) (R.v i)
  d i := join_hasDeriv (L.d i) (R.d i) (h i.castSucc) (h i.succ)
  top := L.top.if_le R.top continuous_id continuous_const (by intro x (hx : x = a); subst x; exact h 4)

private def Jet.reflect (J : Jet) : Jet where
  v i x := (-1 : ℝ)^i.val * J.v i (-x)
  d i x := by
    have h := ((J.d i (-x)).comp x (hasDerivAt_neg' x)).const_mul ((-1:ℝ)^i.val)
    convert h using 1 <;> simp [pow_succ]
  top := continuous_const.mul (J.top.comp continuous_neg)

private def zeroJet : Jet where
  v _ _ := 0
  d _ x := hasDerivAt_const x 0
  top := continuous_const

private def halfValues : Fin 5 → ℝ → ℝ :=
  ![closedForm,
    fun x => (2*cos (π*x) - 2 - (2-x)*sin (π*x)*π)/6,
    fun x => ((-π)*sin (π*x) - (2-x)*cos (π*x)*π^2)/6,
    fun x => (2-x)*sin (π*x)*π^3/6,
    fun x => ((-π^3)*sin (π*x) + (2-x)*cos (π*x)*π^4)/6]

private def halfJet : Jet where
  v := halfValues
  d i x := by
    let hL := (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x)
    let hU := (hasDerivAt_id' x).const_mul π
    let hC := hU.cos
    let hS := hU.sin
    fin_cases i
    · change HasDerivAt (fun y : ℝ => (2-y)*(2+cos (π*y))/6 + sin (π*y)/(2*π)) _ x
      apply (((hL.mul (hC.const_add 2)).div_const 6).add (hS.div_const (2*π))).congr_deriv
      dsimp [halfValues]
      field_simp [Real.pi_ne_zero]
      ring
    · convert (((hC.const_mul 2).sub_const 2).sub ((hL.mul hS).mul_const π)).div_const 6 using 1
      all_goals dsimp [halfValues]
      all_goals ring
    · convert ((hS.const_mul (-π)).sub ((hL.mul hC).mul_const (π^2))).div_const 6 using 1
      all_goals dsimp [halfValues]
      all_goals ring
    · convert ((hL.mul hS).mul_const (π^3)).div_const 6 using 1
      all_goals dsimp [halfValues]
      all_goals ring
  top := by
    change Continuous (fun x : ℝ => ((-π^3)*sin (π*x) + (2-x)*cos (π*x)*π^4)/6)
    fun_prop

private theorem half_at_two (i : Fin 5) : halfJet.v i 2 = 0 := by
  fin_cases i <;> norm_num [halfJet, halfValues, closedForm, mul_comm π 2, sin_two_pi, cos_two_pi]

private def positiveJet : Jet := Jet.join 2 halfJet zeroJet half_at_two

private def kernelJet : Jet := Jet.join 0 positiveJet.reflect positiveJet (by
  intro i
  fin_cases i <;> norm_num [Jet.reflect, positiveJet, Jet.join, joinAt, halfJet, halfValues, closedForm])

private theorem positiveJet_eq {x : ℝ} (hx : 0 ≤ x) : positiveJet.v 0 x = normalizedKernel x := by
  by_cases h : x ≤ 2
  · simpa [positiveJet, Jet.join, joinAt, h, halfJet, halfValues] using (normalizedKernel_eq_closedForm hx h).symm
  · simpa [positiveJet, Jet.join, joinAt, h, zeroJet] using (normalizedKernel_of_two_lt (lt_of_not_ge h)).symm

private theorem actualJet : kernelJet.v 0 = normalizedKernel := by
  funext x
  by_cases hx : x ≤ 0
  · simpa [kernelJet, Jet.join, joinAt, hx, Jet.reflect, normalizedKernel_neg] using
      positiveJet_eq (x := -x) (neg_nonneg.mpr hx)
  · simpa [kernelJet, Jet.join, joinAt, hx] using positiveJet_eq (le_of_not_ge hx)

private theorem succ_smooth {n : ℕ} {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ContDiff ℝ n g) : ContDiff ℝ (n+1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
  rwa [show deriv f = g from funext fun x => (hd x).deriv]

theorem normalizedKernel_contDiff_four : ContDiff ℝ 4 normalizedKernel := by
  rw [← actualJet]
  exact succ_smooth (n := 3) (kernelJet.d 0) (succ_smooth (n := 2) (kernelJet.d 1)
    (succ_smooth (n := 1) (kernelJet.d 2) (succ_smooth (n := 0) (kernelJet.d 3) (contDiff_zero.mpr kernelJet.top))))

theorem scaledKernel_contDiff_four (B : ℝ) : ContDiff ℝ 4 (scaledKernel B) :=
  normalizedKernel_contDiff_four.comp (contDiff_id.div_const B)

theorem scaledKernel_contDiff_three (B : ℝ) : ContDiff ℝ 3 (scaledKernel B) :=
  (scaledKernel_contDiff_four B).of_le (by norm_num)

theorem scaledKernel_zero_of_notMem {B x : ℝ} (hB : 0 < B)
    (hx : x ∉ Icc (-(2*B)) (2*B)) : scaledKernel B x = 0 := by
  rcases not_and_or.mp hx with h | h
  · rw [← scaledKernel_even B x]
    apply normalizedKernel_of_two_lt
    apply (lt_div_iff₀ hB).mpr
    linarith
  · exact normalizedKernel_of_two_lt ((lt_div_iff₀ hB).mpr (lt_of_not_ge h))

theorem scaledKernel_hasCompactSupport {B : ℝ} (hB : 0 < B) : HasCompactSupport (scaledKernel B) :=
  HasCompactSupport.intro isCompact_Icc (fun _ => scaledKernel_zero_of_notMem hB)

end Proofs.Beal.ElevenWeilTestSmooth
