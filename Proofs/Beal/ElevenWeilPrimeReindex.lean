module

public import Proofs.Beal.ElevenWeilPrimeIntegral
public import Proofs.Beal.ElevenWeilPrimeWeight

/-! # Finite reindexing of the arithmetic side of the explicit formula -/

@[expose] public noncomputable section
namespace Proofs.Beal.ElevenWeilPrimeReindex

open NumberField IsDedekindDomain MeasureTheory
open ElevenWeilInterface ElevenWeilMangoldt ElevenWeilPrimeWeight ElevenClassCharacterTest
open ElevenWeilAutocorrelation ElevenWeilPrimeIntegral ElevenWeilTestSmooth ElevenWeilTestFourier
open ElevenWeilStrip ElevenWeilClassSeries
open scoped Classical NumberField

variable {K : Type*} [Field K] [NumberField K]
local notation "O" => 𝓞 K

private abbrev ByNorm (K : Type*) [Field K] [NumberField K] (X : ℕ) :=
  Σ n : ↥(Finset.Icc 1 X), PowersAt K n.val

private abbrev ByPrime (K : Type*) [Field K] [NumberField K] (X : ℕ) :=
  Σ v : ↥(primesUpTo K X), ↥(exponents X (primeNorm v.val))

private def powerEquiv (K : Type*) [Field K] [NumberField K] (X : ℕ) :
    ByNorm K X ≃ ByPrime K X where
  toFun a := by
    let v := a.2.val.1
    let j := a.2.val.2
    have hj : 1 ≤ j := a.2.property.1
    have hq := two_le_primeNorm v
    have hpow : primeNorm v ^ j ≤ X := a.2.property.2.le.trans (Finset.mem_Icc.mp a.1.property).2
    have hv : primeNorm v ≤ primeNorm v ^ j := by
      simpa only [pow_one] using Nat.pow_le_pow_right (n := primeNorm v) (by omega) hj
    exact ⟨⟨v, mem_primesUpTo.mpr (hv.trans hpow)⟩, ⟨j, (mem_exponents_of_two_le hq).mpr ⟨hj, hpow⟩⟩⟩
  invFun a := by
    let v := a.1.val
    let j := a.2.val
    have hq := two_le_primeNorm v
    have hj := (mem_exponents_of_two_le hq).mp a.2.property
    exact ⟨⟨primeNorm v ^ j, Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by omega), hj.2⟩⟩,
      ⟨(v,j), hj.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨n, hn⟩, ⟨⟨v,j⟩, hj, he⟩⟩
    change primeNorm v ^ j = n at he
    subst n
    rfl
  right_inv := by
    rintro ⟨⟨v,hv⟩, ⟨j,hj⟩⟩
    rfl

/-- Every positive prime power up to X occurs once in its norm fiber and once in the
list of exponents for its own prime ideal. Distinct primes may share the same norm. -/
theorem sum_powersAt {A : Type*} [AddCommMonoid A] (X : ℕ) (f : HeightOneSpectrum O → ℕ → A) :
    (∑ n ∈ Finset.Icc 1 X, ∑ z : PowersAt K n, f z.val.1 z.val.2) =
      ∑ v ∈ primesUpTo K X, ∑ j ∈ exponents X (primeNorm v), f v j := by
  calc
    _ = ∑ a : ByNorm K X, f a.2.val.1 a.2.val.2 := by
      rw [Fintype.sum_sigma]
      exact (Finset.sum_coe_sort _ (fun n => ∑ z : PowersAt K n, f z.val.1 z.val.2)).symm
    _ = ∑ a : ByPrime K X, f a.1.val a.2.val :=
      (powerEquiv K X).sum_comp (fun a => f a.1.val a.2.val)
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_coe_sort]
      exact Finset.sum_coe_sort (primesUpTo K X) (fun v => ∑ j ∈ exponents X (primeNorm v), f v j)

private theorem twice_power (B : ℝ) (q j : ℕ) (hq : 2 ≤ q) (u : ℤˣ) :
    2 * ((((u : ℤ) : ℂ)^j * (Real.log q : ℂ)) *
      ((scaledKernel B (Real.log (q^j : ℕ)) / Real.cosh (Real.log (q^j : ℕ)/2) /
        Real.sqrt (q^j : ℕ) : ℝ) : ℂ)) = ((primeWeight B q j * signVal (u^j) : ℝ) : ℂ) := by
  rw [← explicit_eq_primeWeight B hq]
  simp only [signVal, Units.val_pow_eq_pow_val, Int.cast_pow, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  ring

/-- Doubling the finite Fourier coefficient sum gives the signed prime-weight sum at
the same cutoff, with the sign raised to the positive ideal-power exponent. -/
theorem twice_normContribution_sum (χ : ClassGroup O →* ℤˣ) (B : ℝ) (X : ℕ) :
    2 * (∑ n ∈ Finset.Icc 1 X, normContribution χ (scaledKernel B) n) =
      (signedSum K X (primeWeight B) (fun v => χ (primeClass v)) : ℂ) := by
  let f (v : HeightOneSpectrum O) (j : ℕ) : ℂ := ↑(primeWeight B (primeNorm v) j * signVal ((χ (primeClass v))^j))
  calc
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ z : PowersAt K n, f z.val.1 z.val.2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [normContribution, mangoldtCoeff, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simpa only [f, z.property.2] using
        twice_power B (primeNorm z.val.1) z.val.2 (two_le_primeNorm _) (χ (primeClass z.val.1))
    _ = _ := by
      rw [sum_powersAt X f]
      simp only [signedSum, primeTerm, f, Complex.ofReal_sum]

/-- The full arithmetic integral on the absolutely convergent vertical line, with
both sides' normalization and the exact support cutoff of the scaled test. -/
theorem twice_vertical_eq_signedSum (χ : ClassGroup O →* ℤˣ) {B σ : ℝ} (hB : 0 < B) (hσ : 1 < σ) :
    2 * (∫ u : ℝ, -logDeriv (classLSeries K χ) (line σ u) *
      compactTransform (scaledKernel B) (2*B) (line σ u)) =
      (signedSum K ⌊Real.exp (2*B)⌋₊ (primeWeight B) (fun v => χ (primeClass v)) : ℂ) := by
  rw [vertical_logDeriv χ (scaledKernel_contDiff_four B).continuous (scaledKernel_even B)
    (by linarith : 0 ≤ 2*B) (fun _ => scaledKernel_zero_of_notMem hB) hσ (scaled_fourier_integrable hB σ)]
  exact twice_normContribution_sum χ B _

/-- Specialization at the B15 width with the certified integer endpoint. -/
theorem b15_twice_vertical (χ : ClassGroup O →* ℤˣ) {σ : ℝ} (hσ : 1 < σ) :
    2 * (∫ u : ℝ, -logDeriv (classLSeries K χ) (line σ u) *
      compactTransform (scaledKernel b15Width) (2*b15Width) (line σ u)) =
      (signedSum K 58952625459 (primeWeight b15Width) (fun v => χ (primeClass v)) : ℂ) := by
  simpa only [b15_cutoff] using twice_vertical_eq_signedSum χ (by norm_num [b15Width] : 0 < b15Width) hσ

end Proofs.Beal.ElevenWeilPrimeReindex
