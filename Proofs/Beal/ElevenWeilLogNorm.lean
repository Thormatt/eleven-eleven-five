module

public import Proofs.Beal.ElevenWeilInterface
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # The signed prime-power divisor sum for the logarithm of an ideal norm -/

@[expose] public section

namespace Proofs.Beal.ElevenWeilLogNorm

open NumberField IsDedekindDomain ElevenClassCharacterTest ElevenWeilInterface
open scoped NumberField nonZeroDivisors Classical

variable {L : Type*} [Field L] [NumberField L]

local notation "O" => 𝓞 L
local notation "NI" => (Ideal O)⁰

/-- The nonzero integral ideal attached to a finite place. -/
noncomputable def primeIdeal (v : HeightOneSpectrum O) : NI :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- The exponent of a prime in the Dedekind factorization. -/
noncomputable def exponent (I : NI) (v : HeightOneSpectrum O) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I.val).factors

noncomputable def support (I : NI) : Finset (HeightOneSpectrum O) :=
  (Ideal.hasFiniteMulSupport (nonZeroDivisors.ne_zero I.property)).toFinset

theorem prime_pow_dvd_iff (I : NI) (v : HeightOneSpectrum O) (j : ℕ) :
    v.asIdeal ^ j ∣ I.val ↔ j ≤ exponent I v := by
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
  exact Associates.prime_pow_dvd_iff_le
    (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero I.property)) v.associates_irreducible

/-- The complementary integral ideal exists even for the largest dividing prime power. -/
theorem exists_complement (I : NI) (v : HeightOneSpectrum O) {j : ℕ} (hj : j ≤ exponent I v) :
    ∃ J : NI, primeIdeal v ^ j * J = I := by
  obtain ⟨J, hJ⟩ := (prime_pow_dvd_iff I v j).2 hj
  have hne : J ≠ 0 := by
    intro h
    apply nonZeroDivisors.ne_zero I.property
    simpa [h] using hJ
  exact ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hne⟩, Subtype.ext hJ.symm⟩

noncomputable def complement (I : NI) (v : HeightOneSpectrum O) (j : ℕ) (hj : j ≤ exponent I v) :
    NI := (exists_complement I v hj).choose

theorem primePower_mul_complement (I : NI) (v : HeightOneSpectrum O) (j : ℕ)
    (hj : j ≤ exponent I v) : primeIdeal v ^ j * complement I v j hj = I :=
  (exists_complement I v hj).choose_spec

theorem norm_factorization (I : NI) :
    ∏ v ∈ support I, primeNorm v ^ exponent I v = I.val.absNorm := by
  have hI := nonZeroDivisors.ne_zero I.property
  have he := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ (Ideal.hasFiniteMulSupport hI)
    (Finset.Subset.refl _)] at he
  change (∏ v ∈ support I, v.asIdeal ^ exponent I v) = I.val at he
  simpa only [map_prod, map_pow, primeNorm] using congrArg Ideal.absNorm he

theorem log_norm_factorization (I : NI) :
    Real.log (I.val.absNorm : ℝ) =
      ∑ v ∈ support I, (exponent I v : ℝ) * Real.log (primeNorm v : ℝ) := by
  rw [← norm_factorization I, Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    have hpos := two_le_primeNorm v
    exact pow_ne_zero _ (by exact_mod_cast (show primeNorm v ≠ 0 by omega))

theorem sign_mul_complement (χ : ClassGroup O →* ℤˣ) (I : NI) (v : HeightOneSpectrum O)
    (j : ℕ) (hj : j ≤ exponent I v) :
    signVal (χ (primeClass v)) ^ j * signVal (χ (ClassGroup.mk0 (complement I v j hj))) =
      signVal (χ (ClassGroup.mk0 I)) := by
  have hs := congrArg (fun J : NI => signVal (χ (ClassGroup.mk0 J))) (primePower_mul_complement I v j hj)
  simpa only [map_mul, map_pow, signVal, Units.val_mul, Units.val_pow_eq_pow_val, Int.cast_mul,
    Int.cast_pow, primeClass, primeIdeal] using hs

/-- Ideal-by-ideal von Mangoldt identity for the signed coefficients of an ordinary
class character. The Fin index enumerates the positive exponents from one to the
valuation, and each summand retains its actual complementary integral ideal. -/
theorem signed_log_norm (χ : ClassGroup O →* ℤˣ) (I : NI) :
    signVal (χ (ClassGroup.mk0 I)) * Real.log (I.val.absNorm : ℝ) =
      ∑ v ∈ support I, ∑ j : Fin (exponent I v),
        (signVal (χ (primeClass v)) ^ (j.val+1) *
          signVal (χ (ClassGroup.mk0 (complement I v (j.val+1) j.isLt)))) *
            Real.log (primeNorm v : ℝ) := by
  rw [log_norm_factorization, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [sign_mul_complement]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Proofs.Beal.ElevenWeilLogNorm
