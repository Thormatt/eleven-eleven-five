module

public import Proofs.Beal.ElevenWeilMangoldt
public import Mathlib.NumberTheory.LSeries.Deriv

/-! # The derivative of the ordinary class-sign Dirichlet series -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilLogDerivative

open NumberField IsDedekindDomain ElevenWeilInterface ElevenWeilLogNorm ElevenClassCharacterTest
open ElevenWeilClassSeries ElevenWeilMangoldt Finset
open scoped NumberField nonZeroDivisors Classical

variable {L : Type*} [Field L] [NumberField L]
local notation "O" => 𝓞 L

/-- A positive power of a prime ideal determines its base and exponent. -/
private def powerIdeal {n : ℕ} (z : PowersAt L n) : NormIdeals L n :=
  ⟨primeIdeal z.val.1 ^ z.val.2, by
    change Ideal.absNorm (z.val.1.asIdeal ^ z.val.2) = n
    rw [map_pow]
    exact z.property.2⟩

private theorem powerIdeal_injective (n : ℕ) :
    Function.Injective (powerIdeal (L := L) (n := n)) := by
  rintro ⟨⟨v,i⟩,hi,hin⟩ ⟨⟨w,j⟩,hj,hjn⟩ h
  have he : v.asIdeal ^ i = w.asIdeal ^ j := congrArg (fun I : NormIdeals L n => I.1.1) h
  have hr := congrArg Ideal.radical he
  simp only [Ideal.radical_pow _ (by omega : i ≠ 0), Ideal.radical_pow _ (by omega : j ≠ 0),
    v.isPrime.radical, w.isPrime.radical] at hr
  have hvw : v = w := by ext1; exact hr
  subst w
  have hij : i = j := (Nat.pow_right_injective (two_le_primeNorm v)) (hin.trans hjn.symm)
  subst j
  rfl

private theorem sign_norm (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private theorem trivialCoeff (n : ℕ) :
    signedCoeff L 1 n = (Fintype.card (NormIdeals L n) : ℂ) := by
  simp [signedCoeff_eq_sum_ideals]

private theorem coeff_bound (χ : ClassGroup O →* ℤˣ) {n : ℕ} (hn : 1 ≤ n) :
    ‖mangoldtCoeff χ n‖ ≤ ‖LSeries.logMul (signedCoeff L 1) n‖ := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hcard := Fintype.card_le_of_injective _ (powerIdeal_injective (L := L) n)
  calc
    _ ≤ ∑ z : PowersAt L n, ‖((χ (primeClass z.val.1) : ℤ) : ℂ) ^ z.val.2 *
        (Real.log (primeNorm z.val.1 : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : PowersAt L n, Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro z _
      have hq := two_le_primeNorm z.val.1
      have hqn : primeNorm z.val.1 ≤ n := by
        apply le_trans _ z.property.2.le
        simpa only [pow_one] using Nat.pow_le_pow_right (n := primeNorm z.val.1) (by omega)
          (show 1 ≤ z.val.2 from z.property.1)
      rw [norm_mul, norm_pow, sign_norm, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ primeNorm z.val.1 by omega)))]
      exact Real.log_le_log (by exact_mod_cast (show 0 < primeNorm z.val.1 by omega))
        (by exact_mod_cast hqn)
    _ ≤ (Fintype.card (NormIdeals L n) : ℝ) * Real.log (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog
    _ = _ := by
      rw [LSeries.logMul, trivialCoeff, norm_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlog]
      simp [mul_comm]

private theorem abscissa_lt (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (signedCoeff L χ) < s.re := by
  have h : LSeries.abscissaOfAbsConv (signedCoeff L χ) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      signedCoeff_summable L χ (s := (y : ℂ)) hy
  exact lt_of_le_of_lt h (by exact_mod_cast hs)

/-- The prime-power series with logarithmic weights converges absolutely for Re(s)>1. -/
theorem mangoldt_summable (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mangoldtCoeff χ) s := by
  apply (LSeriesSummable_logMul_of_lt_re (abscissa_lt (L := L) 1 hs)).norm.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact LSeries.norm_term_le s (coeff_bound χ hn)

/-- The analytic derivative is minus the product of the ideal class series and its
actual prime-power series throughout the half-plane of absolute convergence. -/
theorem hasDerivAt_classLSeries (χ : ClassGroup O →* ℤˣ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (classLSeries L χ) (-(LSeries (mangoldtCoeff χ) s * classLSeries L χ s)) s := by
  have hc : LSeries.logMul (signedCoeff L χ) =
      LSeries.convolution (mangoldtCoeff χ) (signedCoeff L χ) := by
    funext n
    rw [← signedCoeff_mul_log, LSeries.logMul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm]
  have h := LSeries_hasDerivAt (abscissa_lt χ hs)
  rwa [hc, LSeries_convolution' (mangoldt_summable χ hs) (signedCoeff_summable L χ hs)] at h

end Proofs.Beal.ElevenWeilLogDerivative
