module

public import Proofs.Beal.ElevenWeilLogNorm
public import Proofs.Beal.ElevenWeilClassSeries
public import Mathlib.NumberTheory.LSeries.Convolution

/-! # Ideal von Mangoldt coefficients of the ordinary class-character series -/

@[expose] public section

namespace Proofs.Beal.ElevenWeilMangoldt

open NumberField IsDedekindDomain ElevenWeilInterface ElevenWeilLogNorm ElevenClassCharacterTest
open ElevenWeilClassSeries Finset
open scoped NumberField nonZeroDivisors Classical

noncomputable section

variable {L : Type*} [Field L] [NumberField L]
local notation "O" => 𝓞 L
local notation "NI" => (Ideal O)⁰

variable (L) in
/-- Prime ideals with a specified positive power of norm exactly n. -/
abbrev PowersAt (n : ℕ) := {z : HeightOneSpectrum O × ℕ // 0 < z.2 ∧ primeNorm z.1 ^ z.2 = n}

noncomputable instance (n : ℕ) : Fintype (PowersAt L n) := by
  change Fintype ↥{z : HeightOneSpectrum O × ℕ | 0 < z.2 ∧ primeNorm z.1 ^ z.2 = n}
  refine Set.Finite.fintype ((((primesUpTo L n) ×ˢ (Icc 1 n)).finite_toSet).subset ?_)
  rintro ⟨v,j⟩ ⟨h1, rfl⟩
  have hq := two_le_primeNorm v
  have hv : primeNorm v ≤ primeNorm v ^ j := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (n := primeNorm v) (by omega) (show 1 ≤ j from h1))
  exact Finset.mem_product.mpr ⟨mem_primesUpTo.mpr hv,
    Finset.mem_Icc.mpr ⟨h1, (Nat.lt_pow_self (by omega : 1 < primeNorm v)).le⟩⟩

private abbrev Occurrences (n : ℕ) := Σ I : NormIdeals L n,
  Σ v : ↥(support I.1), Fin (exponent I.1 v.1)

private abbrev Factors (n : ℕ) := Σ d : ↥n.divisorsAntidiagonal,
  PowersAt L d.1.1 × NormIdeals L d.1.2

/-- Supports consist exactly of primes of positive valuation. -/
theorem mem_support_iff {I : NI} {v : HeightOneSpectrum O} :
    v ∈ support I ↔ 0 < exponent I v := by
  let S := Function.mulSupport (fun w : HeightOneSpectrum O => w.maxPowDividing I.val)
  have hS : S.Finite := Ideal.hasFiniteMulSupport (nonZeroDivisors.ne_zero I.property)
  change v ∈ hS.toFinset ↔ _
  refine (hS.mem_toFinset : v ∈ hS.toFinset ↔ v ∈ S).trans ?_
  change v.asIdeal ^ exponent I v ≠ 1 ↔ _
  constructor
  · intro hv
    by_contra! he
    exact hv (by simp [show exponent I v = 0 by omega])
  · intro he hu
    have hunit := (isUnit_pow_iff (show exponent I v ≠ 0 by omega)).mp
      (hu ▸ isUnit_one : IsUnit (v.asIdeal ^ exponent I v))
    exact v.isPrime.ne_top (Ideal.isUnit_iff.mp hunit)

private theorem norm_mul_primePower (v : HeightOneSpectrum O) (j : ℕ) (J : NI) :
    Ideal.absNorm ((primeIdeal v ^ j * J : NI) : Ideal O) = primeNorm v ^ j * Ideal.absNorm J.1 := by
  change Ideal.absNorm (v.asIdeal ^ j * J.1) = _
  rw [map_mul, map_pow]

private def factorOccurrence {n : ℕ} (o : Occurrences (L := L) n) : Factors (L := L) n := by
  let I := o.1.val
  let v := o.2.1.val
  let j := o.2.2.val + 1
  let J := complement I v j o.2.2.isLt
  have hI : primeIdeal v ^ j * J = I := primePower_mul_complement I v j o.2.2.isLt
  have hn : primeNorm v ^ j * J.val.absNorm = n := by
    rw [← norm_mul_primePower, hI]
    exact o.1.property
  exact ⟨⟨(primeNorm v ^ j, J.val.absNorm), Nat.mem_divisorsAntidiagonal.mpr
    ⟨hn, o.1.property ▸ Ideal.absNorm_ne_zero_of_nonZeroDivisors I⟩⟩,
    ⟨(v,j), Nat.zero_lt_succ _, rfl⟩, ⟨J,rfl⟩⟩

private def multiplyFactor {n : ℕ} (f : Factors (L := L) n) : Occurrences (L := L) n := by
  let v := f.2.1.val.1
  let j := f.2.1.val.2
  let J := f.2.2.val
  let I := primeIdeal v ^ j * J
  have hj : 0 < j := f.2.1.property.1
  have hn : I.val.absNorm = n := by
    rw [norm_mul_primePower, f.2.1.property.2, f.2.2.property]
    exact (Nat.mem_divisorsAntidiagonal.mp f.1.property).1
  have hv : j ≤ exponent I v :=
    (prime_pow_dvd_iff I v j).mp ⟨J.val, rfl⟩
  have hidx : j-1 < exponent I v := by omega
  exact ⟨⟨I, hn⟩, ⟨v, mem_support_iff.mpr (hj.trans_le hv)⟩, ⟨j-1, hidx⟩⟩

private theorem occurrences_ext {n : ℕ} {a b : Occurrences (L := L) n}
    (hI : a.1.val = b.1.val) (hv : a.2.1.val = b.2.1.val) (hj : a.2.2.val = b.2.2.val) : a = b := by
  rcases a with ⟨⟨I, hI'⟩, ⟨v, hv'⟩, ⟨j, hj'⟩⟩
  rcases b with ⟨⟨I', _⟩, ⟨v', _⟩, ⟨j', _⟩⟩
  dsimp only at hI hv hj
  subst I'; subst v'; subst j'
  rfl

private theorem factors_ext {n : ℕ} {a b : Factors (L := L) n}
    (hv : a.2.1.val.1 = b.2.1.val.1) (hj : a.2.1.val.2 = b.2.1.val.2)
    (hJ : a.2.2.val = b.2.2.val) : a = b := by
  rcases a with ⟨⟨⟨k, m⟩, hd⟩, ⟨⟨v,j⟩, hj', hk⟩, ⟨J, hm⟩⟩
  rcases b with ⟨⟨⟨k', m'⟩, hd'⟩, ⟨⟨v',j'⟩, _, hk'⟩, ⟨J', hm'⟩⟩
  dsimp only at hv hj hJ hk hk' hm hm'
  subst v'; subst j'; subst J'; subst k; subst m; subst k'; subst m'
  rfl

private noncomputable def factorEquiv (n : ℕ) :
    Occurrences (L := L) n ≃ Factors (L := L) n where
  toFun := factorOccurrence
  invFun := multiplyFactor
  left_inv o := by
    apply occurrences_ext
    · exact primePower_mul_complement o.1.val o.2.1.val (o.2.2.val+1) o.2.2.isLt
    · rfl
    · exact Nat.add_sub_cancel _ _
  right_inv f := by
    let v := f.2.1.val.1
    let j := f.2.1.val.2
    let J := f.2.2.val
    have hj : 0 < j := f.2.1.property.1
    have he : j - 1 + 1 = j := by omega
    apply factors_ext
    · rfl
    · exact he
    · have hj' : j-1+1 ≤ exponent (primeIdeal v ^ j * J) v := (multiplyFactor f).2.2.isLt
      change complement (primeIdeal v ^ j * J) v (j-1+1) hj' = J
      have hm := primePower_mul_complement (primeIdeal v ^ j * J) v (j-1+1) hj'
      have hpow : primeIdeal v ^ (j-1+1) = primeIdeal v ^ j := congrArg _ he
      exact mul_left_cancel (by rwa [hpow] at hm)

/-- Coefficient of norm n obtained by summing over actual positive powers of prime ideals. -/
def mangoldtCoeff (χ : ClassGroup O →* ℤˣ) (n : ℕ) : ℂ :=
  ∑ z : PowersAt L n, ((χ (primeClass z.val.1) : ℤ) : ℂ) ^ z.val.2 *
    (Real.log (primeNorm z.val.1 : ℝ) : ℂ)

private def factorTerm (χ : ClassGroup O →* ℤˣ) {n : ℕ} (f : Factors (L := L) n) : ℂ :=
  ((χ (primeClass f.2.1.val.1) : ℤ) : ℂ) ^ f.2.1.val.2 *
    (Real.log (primeNorm f.2.1.val.1 : ℝ) : ℂ) *
    ((χ (ClassGroup.mk0 f.2.2.val) : ℤ) : ℂ)

private theorem sum_over_ideal (χ : ClassGroup O →* ℤˣ) {n : ℕ} (I : NormIdeals L n) :
    ((χ (ClassGroup.mk0 I.1) : ℤ) : ℂ) * (Real.log (n : ℝ) : ℂ) =
      ∑ v : ↥(support I.1), ∑ j : Fin (exponent I.1 v.val),
        factorTerm χ (factorOccurrence ⟨I, v, j⟩) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (signed_log_norm χ I.1)
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, signVal,
    Complex.ofReal_intCast, I.property] at h
  refine h.trans ?_
  change _ = ∑ v : ↥(support I.1), ∑ j : Fin (exponent I.1 v.val),
    ((χ (primeClass v.val) : ℤ) : ℂ) ^ (j.val+1) * (Real.log (primeNorm v.val : ℝ) : ℂ) *
      ((χ (ClassGroup.mk0 (complement I.1 v.val (j.val+1) j.isLt)) : ℤ) : ℂ)
  rw [← Finset.sum_coe_sort (support I.1) (fun v => ∑ j : Fin (exponent I.1 v),
    (((χ (primeClass v) : ℤ) : ℂ) ^ (j.val+1) *
      ((χ (ClassGroup.mk0 (complement I.1 v (j.val+1) j.isLt)) : ℤ) : ℂ)) *
      (Real.log (primeNorm v : ℝ) : ℂ))]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- On the norm fibers, the signed ideal logarithm is exactly the Dirichlet convolution
of the prime-power coefficient and the ordinary class-character coefficient. -/
theorem signedCoeff_mul_log (χ : ClassGroup O →* ℤˣ) (n : ℕ) :
    signedCoeff L χ n * (Real.log (n : ℝ) : ℂ) =
      LSeries.convolution (mangoldtCoeff χ) (signedCoeff L χ) n := by
  calc
    _ = ∑ o : Occurrences (L := L) n, factorTerm χ ((factorEquiv n) o) := by
      rw [signedCoeff_eq_sum_ideals, Finset.sum_mul, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Fintype.sum_sigma]
      exact sum_over_ideal χ I
    _ = ∑ f : Factors (L := L) n, factorTerm χ f := (factorEquiv n).sum_comp _
    _ = _ := by
      rw [LSeries.convolution_def, Fintype.sum_sigma]
      dsimp only
      conv_rhs => rw [← Finset.sum_coe_sort n.divisorsAntidiagonal
        (fun p : ℕ × ℕ => mangoldtCoeff χ p.1 * signedCoeff L χ p.2)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_prod_type, mangoldtCoeff, signedCoeff_eq_sum_ideals, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl

end

end Proofs.Beal.ElevenWeilMangoldt
