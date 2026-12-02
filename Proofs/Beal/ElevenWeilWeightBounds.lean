module

public import Proofs.Beal.ElevenWeilPrimeWeight
public import Proofs.Beal.ElevenWeilShape
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Scalar prime-weight bounds at bin endpoints -/

@[expose] public section
namespace Proofs.Beal.ElevenWeilWeightBounds

open Real Set Finset
open ElevenWeilAutocorrelation ElevenWeilKernel ElevenWeilShape ElevenWeilPrimeWeight

/-- The scalar bin weight. A term with prime norm `q` and exponent `j>0` has weight
`scalarWeight (q^j) / j`. -/
noncomputable def scalarWeight (x : ℝ) : ℝ :=
  4 * log x * normalizedKernel (log x / b15Width) / (1+x)

theorem primeWeight_eq_scalar_div {q j : ℕ} (hj : 0 < j) :
    primeWeight b15Width q j = scalarWeight (q^j : ℕ) / j := by
  rw [primeWeight_eq_archived b15Width hj rfl, scalarWeight]
  rw [div_div, mul_comm (1+_)]

theorem log_ratio_antitoneOn : AntitoneOn (fun x : ℝ ↦ log x / (1+x)) (Ici 4) := by
  have h4 : (5/4 : ℝ) ≤ log 4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    linarith [log_two_gt_d9]
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
  · refine (continuousOn_log.mono (fun x hx ↦ ?_)).div (by fun_prop) (fun x hx ↦ ?_)
    · have : (4:ℝ) ≤ x := hx
      exact (by linarith : x ≠ 0)
    · have : (4:ℝ) ≤ x := hx
      linarith
  · intro x hx
    have hx4 := Set.mem_Ici.mp (interior_subset hx)
    have hp : 0 < x := by linarith
    exact ((hasDerivAt_log hp.ne').div ((hasDerivAt_id' x).const_add 1) (by linarith)).hasDerivWithinAt
  · intro x hx
    have hx4 := Set.mem_Ici.mp (interior_subset hx)
    have hx0 : 0 < x := by linarith
    have hlog := h4.trans (log_le_log (by norm_num) hx4)
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [mul_one, mul_add, inv_mul_cancel₀ hx0.ne', mul_one]
    have hI : x⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hx4
    linarith

/-- The scalar weight decreases throughout the bins, including beyond the compact support. -/
theorem scalarWeight_antitoneOn : AntitoneOn scalarWeight (Ici 4) := by
  intro x hx y hy hxy
  have hx0 : 1 ≤ x := by have := Set.mem_Ici.mp hx; linarith
  have hy0 := hx0.trans hxy
  have hB : 0 < b15Width := by norm_num [b15Width]
  have hk := normalizedKernel_antitoneOn (div_nonneg (log_nonneg hx0) hB.le)
    (div_nonneg (log_nonneg hy0) hB.le)
    (div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le hx0) hxy) hB.le)
  have hm := mul_le_mul (log_ratio_antitoneOn hx hy hxy) hk (normalizedKernel_nonneg _)
    (div_nonneg (log_nonneg hx0) (by linarith))
  unfold scalarWeight
  convert mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring

/-- Integral real and imaginary parts of `I^k`. -/
def phase : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (-(phase k).2, (phase k).1)

private theorem phase_cast (k : ℕ) :
    Complex.mk ((phase k).1 : ℝ) ((phase k).2 : ℝ) = Complex.I ^ k := by
  induction k with
  | zero => apply Complex.ext <;> norm_num [phase]
  | succ k ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;> simp [phase, Complex.mul_re, Complex.mul_im]

/-- Taylor coordinates of `exp(I·u)` at a rational center. -/
def trigPoly (u : ℚ) (N : ℕ) (part : ℤ × ℤ → ℤ) : ℚ :=
  ∑ k ∈ range N, (part (phase k) : ℚ) * u^k / k.factorial

private theorem trigPoly_spec (u : ℚ) (N : ℕ) :
    Complex.mk ((trigPoly u N Prod.fst : ℚ) : ℝ) ((trigPoly u N Prod.snd : ℚ) : ℝ) =
      ∑ k ∈ range N, ((u : ℂ) * Complex.I)^k / k.factorial := by
  apply Complex.ext <;> simp only [trigPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast, Complex.re_sum, Complex.im_sum]
  all_goals
    apply sum_congr rfl
    intro k _
    rw [mul_pow, ← phase_cast k]
    rw [← Complex.ofReal_ratCast u, ← Complex.ofReal_pow]
    simp only [Complex.div_natCast_re, Complex.div_natCast_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring

/-- The rational Taylor error on either trigonometric coordinate. -/
def trigError (u : ℚ) (N : ℕ) : ℚ := 2 * |u|^N / N.factorial

/-- Bound both trigonometric values, including the error from the rational angle center. -/
theorem trig_bounds {x : ℝ} (u : ℚ) (N : ℕ) (e : ℚ)
    (hu : 2 * |u| ≤ N+1) (hx : |x - u| ≤ (e : ℝ)) :
    |cos x - (trigPoly u N Prod.fst : ℝ)| ≤ (e + trigError u N : ℚ) ∧
    |sin x - (trigPoly u N Prod.snd : ℝ)| ≤ (e + trigError u N : ℚ) := by
  have hu' : 2 * |(u : ℝ)| ≤ (N : ℝ)+1 := by exact_mod_cast hu
  have hn : ‖(u : ℂ) * Complex.I‖ / (N.succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa [Complex.norm_ratCast] using (show |(u : ℝ)| ≤ 1/2*((N : ℝ)+1) by linarith)
  have h := Complex.exp_bound' hn
  rw [← trigPoly_spec, norm_mul, Complex.norm_I, mul_one] at h
  have h₁ := (Complex.abs_re_le_norm _).trans h
  have h₂ := (Complex.abs_im_le_norm _).trans h
  rw [← Complex.ofReal_ratCast u] at h₁ h₂
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.norm_real, Real.norm_eq_abs] at h₁ h₂
  have herr : |(u:ℝ)|^N / N.factorial * 2 = (trigError u N : ℝ) := by
    unfold trigError
    push_cast
    ring
  have hRe := h₁.trans_eq herr
  have hIm := h₂.trans_eq herr
  rw [Rat.cast_add]
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add ((abs_cos_sub_cos_le _ _).trans hx) hRe),
    (abs_sub_le _ _ _).trans (add_le_add ((abs_sin_sub_sin_le _ _).trans hx) hIm)⟩


/-- Odd atanh partial sum for a reduced rational logarithm. -/
def logPart (t : ℚ) (N : ℕ) : ℚ := ∑ i ∈ range N, t^(2*i+1) / (2*i+1)

/-- Enclose the logarithm by extracting a known power of two, then evaluating a
short odd series at `(n−2^k)/(n+2^k)`. This ratio is at most a third for the
usual choice `k = floor(log₂(n))`. -/
theorem log_bounds (n k N : ℕ) (hn : 2^k ≤ n) :
    let t : ℚ := ((n : ℚ) - 2^k) / (n + 2^k)
    (k * 0.6931471803 + 2 * logPart t N : ℚ) ≤ log n ∧
      log n ≤ ((k * 0.6931471808 + 2 * (logPart t N + t^(2*N+1)/(1-t^2)) : ℚ) : ℝ) := by
  let t : ℚ := ((n : ℚ) - 2^k) / (n + 2^k)
  have hn' : (2:ℝ)^k ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < 2^k := by positivity
  have hnp : 0 < (n:ℝ) := hp.trans_le hn'
  have ht : (t : ℝ) = ((n:ℝ)-2^k)/(n+2^k) := by simp [t]
  have ht0 : 0 ≤ (t : ℝ) := by rw [ht]; positivity
  have ht1 : (t : ℝ) < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have hid : (1+(t : ℝ))/(1-t) = (n:ℝ)/(2^k) := by
    rw [ht]
    field_simp
    ring
  have hlog : log ((1+(t : ℝ))/(1-t)) = log n - (k:ℝ)*log 2 := by
    rw [hid, Real.log_div hnp.ne' hp.ne', Real.log_pow]
  have hlo := Real.sum_range_le_log_div ht0 ht1 N
  have hhi := Real.log_div_le_sum_range_add ht0 ht1 N
  rw [hlog] at hlo hhi
  have hpcast : (logPart t N : ℝ) = ∑ i ∈ range N, (t:ℝ)^(2*i+1)/(2*i+1) := by
    simp [logPart]
  change ((k * 0.6931471803 + 2 * logPart t N : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((k * 0.6931471808 + 2 * (logPart t N + t^(2*N+1)/(1-t^2)) : ℚ) : ℝ)
  push_cast
  rw [hpcast]
  constructor
  · linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)]


/-- A rational center and absolute error radius. -/
structure Ball where
  center : ℚ
  radius : ℚ

namespace Ball

def Holds (b : Ball) (x : ℝ) : Prop := |x - b.center| ≤ (b.radius : ℝ)
def point (q : ℚ) : Ball := ⟨q, 0⟩
def between (l u : ℚ) : Ball := ⟨(l+u)/2, (u-l)/2⟩
def add (a b : Ball) : Ball := ⟨a.center+b.center, a.radius+b.radius⟩
def neg (a : Ball) : Ball := ⟨-a.center, a.radius⟩
def mul (a b : Ball) : Ball :=
  ⟨a.center*b.center, a.radius*(|b.center|+b.radius)+|a.center| * b.radius⟩

theorem point_spec (q : ℚ) : (point q).Holds q := by simp [Holds, point]

theorem between_spec {l u : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    (between l u).Holds x := by
  simp [Holds, between, abs_le]
  constructor <;> linarith

theorem Holds.add {a b : Ball} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.add b).Holds (x+y) := by
  unfold Holds Ball.add at *
  push_cast
  calc
    _ = |(x-a.center)+(y-b.center)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add ha hb)

theorem Holds.neg {a : Ball} {x : ℝ} (h : a.Holds x) : a.neg.Holds (-x) := by
  simpa only [Holds, Ball.neg, Rat.cast_neg, neg_sub_neg, abs_sub_comm] using h

theorem Holds.mul {a b : Ball} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  unfold Holds Ball.mul at *
  push_cast
  have hy : |y| ≤ |(b.center : ℝ)| + b.radius := by
    have h := abs_add_le (y-b.center) (b.center : ℝ)
    rw [sub_add_cancel] at h
    linarith
  calc
    _ = |(x-a.center)*y + a.center*(y-b.center)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))

end Ball

/-- Rounded inputs for one endpoint. The power-of-two index reduces the logarithm,
and the rational angle is the Taylor center for both trigonometric factors. -/
structure Endpoint where
  power : ℕ
  logLo : ℚ
  logHi : ℚ
  angle : ℚ

def piBall := Ball.between 3.1415926535 3.1415926536
def invTwoPiBall := Ball.between 0.1591549430 0.1591549432

private theorem piBall_spec : piBall.Holds π := by
  apply Ball.between_spec <;> norm_num <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem invTwoPiBall_spec : invTwoPiBall.Holds (1/(2*π)) := by
  apply Ball.between_spec
  · rw [le_div_iff₀ (by positivity)]
    norm_num
    linarith [Real.pi_lt_d20]
  · rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith [Real.pi_gt_d20]

namespace Endpoint

/-- The normalized logarithm and its angle before rounding to the Taylor center. -/
def scaled (r : Endpoint) : Ball := (Ball.between r.logLo r.logHi).mul (Ball.point (5/62))
def theta (r : Endpoint) : Ball := piBall.mul r.scaled
def phaseRadius (r : Endpoint) : ℚ := r.theta.radius + |r.theta.center-r.angle|
def cosine (r : Endpoint) : Ball := ⟨trigPoly r.angle 32 Prod.fst, r.phaseRadius + trigError r.angle 32⟩
def sine (r : Endpoint) : Ball := ⟨trigPoly r.angle 32 Prod.snd, r.phaseRadius + trigError r.angle 32⟩

/-- The closed formula uses a signed sine term, scaled by the positive reciprocal of 2π. -/
def weightBall (n : ℕ) (r : Endpoint) : Ball :=
  let logN := Ball.between r.logLo r.logHi
  let cosTerm := (((Ball.point 2).add r.scaled.neg).mul ((Ball.point 2).add r.cosine)).mul (Ball.point (1/6))
  let h := cosTerm.add (r.sine.mul invTwoPiBall)
  ((Ball.point (4/(1+n))).mul logN).mul h

/-- Rational verification for a supported endpoint. All decimal choices in the input are checked. -/
def checked (n : ℕ) (lo hi : ℚ) (r : Endpoint) : Bool :=
  let t : ℚ := ((n:ℚ)-2^r.power)/(n+2^r.power)
  let a := logPart t 8
  let b := r.weightBall n
  decide (2^r.power ≤ n ∧ n ≤ 58952625459 ∧
    r.logLo ≤ r.power*0.6931471803 + 2*a ∧
    r.power*0.6931471808 + 2*(a+t^17/(1-t^2)) ≤ r.logHi ∧
    2*|r.angle| ≤ 33 ∧ lo ≤ b.center-b.radius ∧ b.center+b.radius ≤ hi)

theorem sound {n : ℕ} {lo hi : ℚ} {r : Endpoint} (hr : r.checked n lo hi = true) :
    (lo : ℝ) ≤ scalarWeight n ∧ scalarWeight n ≤ (hi : ℝ) := by
  obtain ⟨hk, hcut, hlo, hhi, hang, hwl, hwh⟩ := of_decide_eq_true hr
  have hl := log_bounds n r.power 8 hk
  have hl' : (Ball.between r.logLo r.logHi).Holds (log n) :=
    Ball.between_spec ((by exact_mod_cast hlo : (r.logLo:ℝ) ≤ _).trans hl.1)
      (hl.2.trans (by exact_mod_cast hhi))
  have hs : r.scaled.Holds (log n / b15Width) := by
    have heq : log (n:ℝ) / b15Width = log n * ((5/62 : ℚ) : ℝ) := by
      norm_num [b15Width]
      ring
    rw [heq]
    exact hl'.mul (Ball.point_spec _)
  have ha : r.theta.Holds (π*(log n/b15Width)) := piBall_spec.mul hs
  have ha' : |π*(log n/b15Width)-(r.angle:ℝ)| ≤ (r.phaseRadius:ℝ) := by
    unfold phaseRadius
    push_cast
    exact (abs_sub_le _ (r.theta.center:ℝ) _).trans (add_le_add ha le_rfl)
  have ht := trig_bounds r.angle 32 r.phaseRadius (by norm_num; exact hang) ha'
  have hc : r.cosine.Holds (cos (π*(log n/b15Width))) := ht.1
  have hsin : r.sine.Holds (sin (π*(log n/b15Width))) := ht.2
  have hn : 1 ≤ n := (Nat.one_le_pow _ _ (by decide : 0<2)).trans hk
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hB : 0 < b15Width := by norm_num [b15Width]
  have hslo : 0 ≤ log (n:ℝ)/b15Width :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hB.le
  have hcore : (n:ℝ) ≤ Real.exp (2*b15Width) :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp (b15_cutoff.symm ▸ hcut)
  have hshi := (div_le_iff₀ hB).mpr ((Real.log_le_iff_le_exp hn').mpr hcore)
  have h := ((Ball.point_spec (4/(1+n))).mul hl').mul
    (((((Ball.point_spec 2).add hs.neg).mul ((Ball.point_spec 2).add hc)).mul
        (Ball.point_spec (1/6))).add (hsin.mul invTwoPiBall_spec))
  have hw : (r.weightBall n).Holds (scalarWeight n) := by
    convert h using 1 <;> first | rfl | (unfold scalarWeight; rw [normalizedKernel_eq_closedForm hslo hshi]; unfold closedForm; push_cast; ring)
  have hbounds := abs_le.mp hw
  have hwl' : (lo:ℝ) ≤ (r.weightBall n).center - (r.weightBall n).radius := by exact_mod_cast hwl
  have hwh' : ((r.weightBall n).center : ℝ) + (r.weightBall n).radius ≤ hi := by exact_mod_cast hwh
  constructor <;> linarith [hbounds.1, hbounds.2]

end Endpoint

end Proofs.Beal.ElevenWeilWeightBounds
