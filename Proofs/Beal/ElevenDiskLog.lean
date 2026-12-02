module

public import Proofs.Beal.ElevenChabauty
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Reduction of the logarithm series on the dyadic disk

At `W = 2^m u`, divide the integrated differential by `2^m`. Its term of
degree `n+1` equals `2^(mn) u^(n+1) aₙ/(n+1)` for derivative coefficient
`aₙ`. Only degrees one and two can contribute to its residue.
-/

@[expose] public section

namespace Proofs.Beal

/-- Every nonzero parameter from the integral rational disk has a dyadic depth
and a ratio of odd integers as its unit part, including for negative inputs. -/
theorem dyadic_rational_parameter {z : ℚ} (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den) :
    ∃ (m : ℕ) (p q : ℤ), 1 ≤ m ∧ Odd p ∧ Odd q ∧
      2 * z = (2 : ℚ) ^ m * ((p : ℚ) / (q : ℚ)) := by
  have hfin : FiniteMultiplicity (2 : ℤ) z.num :=
    Int.finiteMultiplicity_iff.mpr ⟨by decide, Rat.num_ne_zero.mpr hz⟩
  obtain ⟨p, hnum, hp⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity (2 : ℤ) z.num + 1, p, z.den, by omega, Int.odd_iff.mpr (by omega),
    ?_, ?_⟩
  · exact_mod_cast Nat.odd_iff.mpr (show z.den % 2 = 1 by omega)
  · have hcast : (z.num : ℚ) = 2 ^ multiplicity (2 : ℤ) z.num * (p : ℚ) := by exact_mod_cast hnum
    calc 2 * z = 2 * ((z.num : ℚ) / (z.den : ℚ)) := by rw [Rat.num_div_den]
         _ = _ := by rw [hcast, pow_succ]; push_cast; ring

/-- For integrated degrees at least three, the denominator cannot consume every
factor of two left after dividing the logarithm by `2^m`. -/
theorem dyadic_tail_valuation {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (n + 1).factorization 2 < m * n := by
  have h := Nat.mul_factorization_le (p := 2) (n := n + 1)
  have hmn : n ≤ m * n := by simpa using Nat.mul_le_mul_right n hm
  omega

/-- All normalized coefficients exist integrally in any dyadic coefficient ring
in which odd integers are units. -/
theorem exists_dyadic_integrated_terms_with_dvd {O : Type*} [CommRing O]
    (oddUnits : ∀ j : ℕ, Odd j → IsUnit (j : O)) {m : ℕ} (hm : 1 ≤ m)
    (u : O) (a : ℕ → O) :
    ∃ b : ℕ → O, ∀ n : ℕ, ((n + 1 : ℕ) : O) * b n =
      (2 : O) ^ (m * n) * (u ^ (n + 1) * a n) ∧
      (2 : O) ^ (m * n - (n + 1).factorization 2) ∣ b n := by
  apply Classical.axiomOfChoice (β := fun _ : ℕ => O)
    (r := fun n b => ((n + 1 : ℕ) : O) * b = (2 : O) ^ (m * n) * (u ^ (n + 1) * a n) ∧
      (2 : O) ^ (m * n - (n + 1).factorization 2) ∣ b)
  intro n
  let v := (n + 1).factorization 2
  let k := ordCompl[2] (n + 1)
  have hv : v ≤ m * n := by
    have h := Nat.factorization_lt 2 (show n + 1 ≠ 0 by omega)
    have hmn : n ≤ m * n := by simpa using Nat.mul_le_mul_right n hm
    dsimp [v]
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv
  have hk : (2 : O) ^ v * (k : O) = ((n + 1 : ℕ) : O) := by
    have hnat : 2 ^ v * k = n + 1 := Nat.ordProj_mul_ordCompl_eq_self (n + 1) 2
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun l : ℕ => (l : O)) hnat
  have hodd : Odd k := by
    have hnd : ¬2 ∣ k := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨j, hj⟩ := oddUnits k hodd
  refine ⟨(↑j⁻¹ : O) * (2 ^ e * (u ^ (n + 1) * a n)), ?_, ?_⟩
  · rw [← hk, ← hj, he, pow_add]
    simp [mul_assoc, pow_add]
  · change (2 : O) ^ (m * n - v) ∣ _
    rw [he, Nat.add_sub_cancel_left]
    exact ⟨(↑j⁻¹ : O) * (u ^ (n + 1) * a n), by ring⟩

/-- All normalized coefficients exist integrally in any dyadic coefficient ring
in which odd integers are units. -/
theorem exists_dyadic_integrated_terms {O : Type*} [CommRing O]
    (oddUnits : ∀ j : ℕ, Odd j → IsUnit (j : O)) {m : ℕ} (hm : 1 ≤ m)
    (u : O) (a : ℕ → O) :
    ∃ b : ℕ → O, ∀ n : ℕ, ((n + 1 : ℕ) : O) * b n =
      (2 : O) ^ (m * n) * (u ^ (n + 1) * a n) := by
  obtain ⟨b, hb⟩ := exists_dyadic_integrated_terms_with_dvd oddUnits hm u a
  exact ⟨b, fun n => (hb n).1⟩

variable {O F : Type*} [CommRing O] [IsDomain O] [CharZero O] [CommRing F] [CharP F 2]

omit [IsDomain O] [CharZero O] in
/-- A ratio of odd rational integers has residue one in any characteristic-two
residue field. The equation `d*u=n` expresses the integral unit without division. -/
theorem residue_of_odd_ratio (ρ : O →+* F) {n d : ℤ} {u : O}
    (hn : Odd n) (hd : Odd d) (hu : (d : O) * u = (n : O)) : ρ u = 1 := by
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have cast_odd (j : ℤ) (hj : Odd j) : (j : F) = 1 := by
    obtain ⟨k, rfl⟩ := hj
    push_cast
    simp [htwo]
  simpa only [map_mul, map_intCast, cast_odd n hn, cast_odd d hd, one_mul] using congrArg ρ hu

private theorem dyadic_term_vanishes (ρ : O →+* F) {m n : ℕ} {a b : O}
    (hv : (n + 1).factorization 2 < m * n)
    (h : ((n + 1 : ℕ) : O) * b = (2 : O) ^ (m * n) * a) : ρ b = 0 := by
  let v := (n + 1).factorization 2
  let k := ordCompl[2] (n + 1)
  obtain ⟨e, he⟩ : ∃ e, m * n = v + (e + 1) := by exact ⟨m * n - v - 1, by dsimp [v]; omega⟩
  have hk : (2 : O) ^ v * (k : O) = ((n + 1 : ℕ) : O) := by
    have hnat : 2 ^ v * k = n + 1 := Nat.ordProj_mul_ordCompl_eq_self (n + 1) 2
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun l : ℕ => (l : O)) hnat
  have hcancel : (k : O) * b = (2 : O) ^ (e + 1) * a :=
    mul_left_cancel₀ (pow_ne_zero v (two_ne_zero : (2 : O) ≠ 0)) (by
      rw [← mul_assoc, hk, h, he, pow_add, mul_assoc])
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hkodd : Odd k := by
    have hnd : ¬2 ∣ k := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨j, hj⟩ := hkodd
  have hρk : (k : F) = 1 := by rw [hj]; push_cast; simp [htwo]
  have hρtwo : ρ (2 : O) = 0 := by
    change ρ ((2 : ℕ) : O) = 0
    rw [map_natCast]
    exact htwo
  simpa [map_mul, hρk, hρtwo] using congrArg ρ hcancel

/-- Reduction of one normalized integrated term. The unit part of `W` is
rational and odd, so its residue is one even over the larger residue field. -/
theorem dyadic_integrated_term (ρ : O →+* F) {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {u a b : O} (hu : ρ u = 1)
    (h : ((n + 1 : ℕ) : O) * b = (2 : O) ^ (m * n) * (u ^ (n + 1) * a)) :
    ρ b = if n = 0 ∨ (n = 1 ∧ m = 1) then ρ a else 0 := by
  rcases n with _ | n
  · have hb : b = u * a := by simpa using h
    simp [hb, hu]
  rcases n with _ | n
  · by_cases h₁ : m = 1
    · subst m
      have hb : b = u ^ 2 * a := mul_left_cancel₀ (two_ne_zero : (2 : O) ≠ 0)
        (by simpa using h)
      simp [hb, hu]
    · have hv : (1 + 1 : ℕ).factorization 2 < m * 1 := by
        have hval := Nat.mul_factorization_le (p := 2) (n := 1 + 1)
        omega
      simpa [h₁] using dyadic_term_vanishes ρ hv h
  · simpa using dyadic_term_vanishes ρ (dyadic_tail_valuation hm (by omega)) h

section Limits

variable [TopologicalSpace O] [TopologicalSpace F] [T2Space F]

/-- Reduction of the entire convergent integrated differential. The series
interface supplies integral normalized terms and their limit in the local ring. -/
theorem dyadic_log_residue (ρ : O →+* F) (hρ : Continuous ρ) {m : ℕ} (hm : 1 ≤ m)
    {u logValue : O} (hu : ρ u = 1) (a b : ℕ → O)
    (coeff : ∀ n : ℕ, ((n + 1 : ℕ) : O) * b n =
      (2 : O) ^ (m * n) * (u ^ (n + 1) * a n)) (hs : HasSum b logValue) :
    ρ logValue = ρ (a 0) + if m = 1 then ρ (a 1) else 0 := by
  have reduce (n) := dyadic_integrated_term ρ hm n hu (coeff n)
  have hfinite : HasSum (fun n => ρ (b n)) (∑ n ∈ ({0, 1} : Finset ℕ), ρ (b n)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hn' : n ≠ 0 ∧ n ≠ 1 := by simpa using hn
    simp [reduce, hn'.1, hn'.2]
  have hmap : HasSum (fun n => ρ (b n)) (ρ logValue) := hs.map ρ.toAddMonoidHom hρ
  simpa [reduce] using hmap.unique hfinite

end Limits

open PowerSeries

/-- The integral branch at one exists by compositional inversion of
`(1+X)^5-1`. The invertibility input is just that five is a unit in the local
coefficient ring. The reciprocal branch used in the differential is integral too. -/
theorem exists_eleven_disk_branch {R : Type*} [CommRing R] (h5 : IsUnit (5 : R)) (c : R) :
    ∃ x g : R⟦X⟧, constantCoeff x = 1 ∧
      x ^ 5 = 1 + C (5 * c) * (X + X ^ 2) ∧ x * g = 1 := by
  let P : R⟦X⟧ := (1 + X) ^ 5 - 1
  have hP : constantCoeff P = 0 := by simp [P]
  have hP' : IsUnit (coeff 1 P) := by simpa [P, coeff_one_pow] using h5
  let Q := P.substInvOfIsUnit hP'
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit P hP'
  have hQX : (substAlgHom (R := R) hQ) X = Q := by
    simpa only [coe_substAlgHom] using (subst_X (R := R) hQ)
  have hQpow : (1 + Q) ^ 5 = 1 + X := by
    have h : substAlgHom (R := R) hQ P = X := by
      simpa only [coe_substAlgHom] using P.subst_substInvOfIsUnit_right hP hP'
    have hsub : (1 + Q) ^ 5 - 1 = X := by simpa [P, hQX] using h
    linear_combination hsub
  let f : R⟦X⟧ := C (5 * c) * (X + X ^ 2)
  have hf₀ : constantCoeff f = 0 := by simp [f]
  have hf : HasSubst f := HasSubst.of_constantCoeff_zero' hf₀
  let σ := substAlgHom (R := R) hf
  let x : R⟦X⟧ := 1 + σ Q
  have hfX : σ X = f := by simpa only [σ, coe_substAlgHom] using (subst_X (R := R) hf)
  have hx₀ : constantCoeff x = 1 := by
    have hσ : constantCoeff (σ Q) = 0 := by
      simp only [σ, coe_substAlgHom, constantCoeff.eq_def]
      exact constantCoeff_subst_eq_zero (show MvPowerSeries.constantCoeff f = 0 from hf₀) Q
        (P.constantCoeff_substInvOfIsUnit hP')
    simp [x, hσ]
  refine ⟨x, x.invOfUnit 1, hx₀, ?_, PowerSeries.mul_invOfUnit x 1 (by simpa using hx₀)⟩
  simpa [x, hfX, f] using congrArg σ hQpow

/-- The fifth root of one in the residue field of size 32 is one. -/
theorem fifth_root_one_residue_32 {k : Type*} [Field k] [Fintype k]
    (hcard : Fintype.card k = 32) {w : k} (hw : w ^ 5 = 1) : w = 1 := by
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hf := FiniteField.pow_card_sub_one_eq_one w hw₀
  rw [hcard] at hf
  change w ^ (5 * 6 + 1) = 1 at hf
  rwa [pow_add, pow_mul, hw, one_pow, one_mul, pow_one] at hf

/-- Any two integral lifts in the disk with the same fifth power agree. -/
theorem unique_disk_fifth_root {R k : Type*} [CommRing R] [IsDomain R]
    [CommRing k] [Nontrivial k] [CharP k 2] (ρ : R →+* k) {x y : R}
    (hx : ρ x = 1) (hy : ρ y = 1) (h : x ^ 5 = y ^ 5) : x = y := by
  let s := x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4
  have hprod : (x - y) * s = 0 := by dsimp [s]; linear_combination h
  have hs : s ≠ 0 := by
    intro hz
    have he : (5 : k) = 0 := by
      calc (5 : k) = 1 + 1 + 1 + 1 + 1 := by ring
           _ = 0 := by simpa [s, hx, hy] using congrArg ρ hz
    have ht : (2 : k) = 0 := CharP.cast_eq_zero k 2
    exact (one_ne_zero : (1 : k) ≠ 0) (by linear_combination he - 2 * ht)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hs)

/-- Pullback of the two affine differentials along the formal disk branch.
Multiplication by `1+2W` clears their common denominator. -/
theorem eleven_disk_differentials {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (c : R) (x g : R⟦X⟧) (hcurve : x ^ 5 = 1 + C (5 * c) * (X + X ^ 2))
    (hinv : x * g = 1) :
    derivative x = (1 + 2 * X) * (C c * g ^ 4) ∧
    (x - 1) * derivative x = (1 + 2 * X) * (C c * (g ^ 3 - g ^ 4)) := by
  have heq : x ^ 5 = 1 + (C (5 * c) * X + C (5 * c) * X ^ 2) := by
    simpa only [mul_add] using hcurve
  have hd := congrArg (derivative (R := R)) heq
  rw [derivative_pow, map_add, map_add, derivative_one, derivative_C_mul_X,
    derivative_C_mul_X_sq, zero_add] at hd
  have hfive : (5 : R⟦X⟧) * (x ^ 4 * derivative x) = 5 * (C c * (1 + 2 * X)) := by
    calc _ = C (5 * c) + C (5 * c * 2) * X := by simpa only [mul_assoc, Nat.reduceSub, Nat.cast_ofNat] using hd
         _ = _ := by simp only [map_mul, map_ofNat]; ring
  have hne : (5 : R⟦X⟧) ≠ 0 := by
    intro h
    have hR : (5 : R) = 0 := by simpa only [map_ofNat, map_zero] using congrArg (constantCoeff (R := R)) h
    norm_num at hR
  have hxc : x ^ 4 * derivative x = C c * (1 + 2 * X) := mul_left_cancel₀ hne hfive
  have hfour : x ^ 4 * g ^ 4 = 1 := by rw [← mul_pow, hinv, one_pow]
  have hdx : derivative x = (1 + 2 * X) * (C c * g ^ 4) := by
    calc derivative x = (x ^ 4 * g ^ 4) * derivative x := by rw [hfour, one_mul]
         _ = (x ^ 4 * derivative x) * g ^ 4 := by ring
         _ = _ := by rw [hxc]; ring
  have hthree : x * g ^ 4 = g ^ 3 := by calc
    x * g ^ 4 = (x * g) * g ^ 3 := by ring
    _ = _ := by rw [hinv, one_mul]
  refine ⟨hdx, ?_⟩
  rw [hdx]
  linear_combination (1 + 2 * X) * C c * hthree

/-- First jet of the reciprocal branch on the C3 disk. Here `π = 5c`, `x`
satisfies the fifth-power equation, and `g` is its multiplicative inverse. -/
theorem eleven_disk_reciprocal_jet (c : O) (x g : O⟦X⟧) (hx : constantCoeff x = 1)
    (hcurve : x ^ 5 = 1 + C (5 * c) * (X + X ^ 2)) (hinv : x * g = 1) :
    constantCoeff g = 1 ∧ coeff 1 g = -c := by
  have hx1' := congrArg (coeff (R := O) 1) hcurve
  have hx1eq : (5 : O) * coeff 1 x = 5 * c := by
    simpa [coeff_one_pow, coeff_one_mul, coeff_X_pow, hx] using hx1'
  have hx1 : coeff 1 x = c := mul_left_cancel₀ (by norm_num : (5 : O) ≠ 0) hx1eq
  have hg : constantCoeff g = 1 := by
    simpa [hx] using congrArg (constantCoeff (R := O)) hinv
  have hg1 : c + coeff 1 g = 0 := by
    simpa [coeff_one_mul, hx, hx1, hg] using congrArg (coeff (R := O) 1) hinv
  exact ⟨hg, by linear_combination hg1⟩

/-- Normalized integrated series for derivative coefficients `a` at `W=2^m u`.
The displayed recurrence avoids division in the integral coefficient ring. -/
def IsDyadicIntegral [TopologicalSpace O] (m : ℕ) (u : O) (a : ℕ → O) (value : O) : Prop :=
  ∃ b : ℕ → O, (∀ n : ℕ, ((n + 1 : ℕ) : O) * b n =
    (2 : O) ^ (m * n) * (u ^ (n + 1) * a n)) ∧ HasSum b value

open Filter
open scoped Topology

/-- The integrated differential converges in a complete nonarchimedean ring
with the dyadic topology. For any prescribed accuracy `2^k`, all normalized
terms with `n ≥ 2k+2` belong to `2^k O`. -/
theorem exists_dyadic_integral {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanAddGroup R] [CompleteSpace R]
    (oddUnits : ∀ j : ℕ, Odd j → IsUnit (j : R))
    (dyadic : ∀ U ∈ 𝓝 (0 : R), ∃ k : ℕ, ∀ y : R, (2 : R) ^ k ∣ y → y ∈ U)
    {m : ℕ} (hm : 1 ≤ m) (u : R) (a : ℕ → R) :
    ∃ value : R, IsDyadicIntegral m u a value := by
  obtain ⟨b, hb⟩ := exists_dyadic_integrated_terms_with_dvd oddUnits hm u a
  have hs : Summable b := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, Filter.tendsto_def]
    intro U hU
    obtain ⟨k, hk⟩ := dyadic U hU
    apply Filter.eventually_atTop.2
    refine ⟨2 * k + 2, fun n hn => hk (b n) ?_⟩
    have hv := Nat.mul_factorization_le (p := 2) (n := n + 1)
    have hmn : n ≤ m * n := by simpa using Nat.mul_le_mul_right n hm
    exact (pow_dvd_pow (2 : R) (show k ≤ m * n - (n + 1).factorization 2 by omega)).trans (hb n).2
  obtain ⟨value, hsum⟩ := hs
  exact ⟨value, b, fun n => (hb n).1, hsum⟩

/-- In a Hausdorff integral coefficient ring the normalized primitive is
unique. Cancelling `n+1` determines each term before taking the limit. -/
theorem IsDyadicIntegral.unique [TopologicalSpace O] [T2Space O] {m : ℕ} {u L₁ L₂ : O}
    {a : ℕ → O} (h₁ : IsDyadicIntegral m u a L₁) (h₂ : IsDyadicIntegral m u a L₂) :
    L₁ = L₂ := by
  obtain ⟨b₁, hb₁, hs₁⟩ := h₁
  obtain ⟨b₂, hb₂, hs₂⟩ := h₂
  have h : b₁ = b₂ := by
    funext n
    exact mul_left_cancel₀ (show ((n + 1 : ℕ) : O) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
      ((hb₁ n).trans (hb₂ n).symm)
  exact (h ▸ hs₁ : HasSum b₂ L₁).unique hs₂

/-- The two normalized logarithm coordinates reduce to `(c,c²)` at depth one
and `(c,0)` at every greater depth, for every rational odd unit `u`. The
geometric inputs are the branch equation and integral expansions of the two
Abel–Jacobi coordinates with derivatives `c g⁴` and `c(g³−g⁴)`. -/
theorem eleven_disk_log_residues [TopologicalSpace O] [TopologicalSpace F] [T2Space F]
    (ρ : O →+* F) (hρ : Continuous ρ)
    {m : ℕ} (hm : 1 ≤ m) {c u L₁ L₂ : O} (hu : ρ u = 1)
    (x g : O⟦X⟧) (hx : constantCoeff x = 1)
    (hcurve : x ^ 5 = 1 + C (5 * c) * (X + X ^ 2)) (hinv : x * g = 1)
    (h₁ : IsDyadicIntegral m u (fun n => c * coeff n (g ^ 4)) L₁)
    (h₂ : IsDyadicIntegral m u (fun n => c * coeff n (g ^ 3 - g ^ 4)) L₂) :
    ρ L₁ = ρ c ∧ ρ L₂ = if m = 1 then (ρ c) ^ 2 else 0 := by
  obtain ⟨hg, hg1⟩ := eleven_disk_reciprocal_jet c x g hx hcurve hinv
  obtain ⟨b₁, hrec₁, hs₁⟩ := h₁
  obtain ⟨b₂, hrec₂, hs₂⟩ := h₂
  have hr₁ := dyadic_log_residue ρ hρ hm hu _ _ hrec₁ hs₁
  have hr₂ := dyadic_log_residue ρ hρ hm hu _ _ hrec₂ hs₂
  have hc₁₀ : c * coeff 0 (g ^ 4) = c := by simp [coeff_zero_eq_constantCoeff_apply, hg]
  have hc₂₀ : c * coeff 0 (g ^ 3 - g ^ 4) = 0 := by simp [coeff_zero_eq_constantCoeff_apply, hg]
  have hfour : ρ (4 : O) = 0 := by
    change ρ ((4 : ℕ) : O) = _
    rw [map_natCast]
    have ht : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination 2 * ht
  have hc₁₁ : ρ (c * coeff 1 (g ^ 4)) = 0 := by
    simp [coeff_one_pow, hg, hg1, hfour]
  have hc₂₁ : c * coeff 1 (g ^ 3 - g ^ 4) = c ^ 2 := by
    simp [coeff_one_pow, hg, hg1]
    ring
  change ρ L₁ = ρ (c * coeff 0 (g ^ 4)) + _ at hr₁
  change ρ L₂ = ρ (c * coeff 0 (g ^ 3 - g ^ 4)) + _ at hr₂
  exact ⟨by simpa only [hc₁₀, hc₁₁, ite_self, add_zero] using hr₁,
    by simpa only [hc₂₀, hc₂₁, map_zero, zero_add, map_pow] using hr₂⟩

omit [CharP F 2] in
/-- A nonzero first residue detects the unnormalized logarithm at every depth. -/
theorem dyadic_log_ne_zero (ρ : O →+* F) {m : ℕ} {c L₁ : O}
    (hc : ρ c ≠ 0) (h₁ : ρ L₁ = ρ c) : (2 : O) ^ m * L₁ ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_
  intro h
  exact hc (h₁.symm.trans (by simp [h]))

/-- Exact divisibility in the local ring from a nonzero normalized residue. -/
theorem dyadic_log_exact_depth (ρ : O →+* F) (d : ℕ) {v : O} (hv : ρ v ≠ 0) :
    (2 : O) ^ d ∣ (2 : O) ^ d * v ∧ ¬ (2 : O) ^ (d + 1) ∣ (2 : O) ^ d * v := by
  refine ⟨⟨v, rfl⟩, ?_⟩
  rintro ⟨k, hk⟩
  have he : v = 2 * k := mul_left_cancel₀ (pow_ne_zero d (two_ne_zero : (2 : O) ≠ 0))
    (by simpa only [pow_succ, mul_assoc] using hk)
  have hρtwo : ρ (2 : O) = 0 := by
    change ρ ((2 : ℕ) : O) = _
    rw [map_natCast]
    exact CharP.cast_eq_zero F 2
  exact hv (by simp [he, hρtwo])

/-- A dyadic half is shallow, with zero residue, or deepest, with the original
normalized residues. Here `p` and `q` give the two additive coordinates of the
integral logarithm divided by two. The C3 normalization takes `d=m−1`. -/
theorem dyadic_half_residues {L : Type*} [AddCommGroup L] (ρ : O →+* F) (p q : L →+ O)
    {d n : ℕ} {D Q : L} {v₁ v₂ : O} (h₁ : p D = 2 ^ d * v₁)
    (h₂ : q D = 2 ^ d * v₂) (hv : ρ v₁ ≠ 0) (hQ : (2 ^ n : ℕ) • Q = D) :
    n ≤ d ∧ (ρ (p Q), ρ (q Q)) = if n = d then (ρ v₁, ρ v₂) else (0, 0) := by
  have h (g : L →+ O) : (2 : O) ^ n * g Q = g D := by
    simpa [nsmul_eq_mul] using congrArg g hQ
  have hn : n ≤ d := by
    by_contra! hlt
    apply (dyadic_log_exact_depth ρ d hv).2
    exact (pow_dvd_pow (2 : O) hlt).trans ⟨p Q, ((h p).trans h₁).symm⟩
  refine ⟨hn, ?_⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hn
  have cancel {g : L →+ O} {v : O} (hg : g D = 2 ^ d * v) : g Q = 2 ^ e * v :=
    mul_left_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : O) ≠ 0))
      (by simpa only [he, pow_add, mul_assoc] using (h g).trans hg)
  rw [cancel h₁, cancel h₂]
  cases e with
  | zero => simp [he]
  | succ e =>
    have hn' : n ≠ d := by omega
    have hρtwo : ρ (2 : O) = 0 := by
      change ρ ((2 : ℕ) : O) = _
      rw [map_natCast]
      exact CharP.cast_eq_zero F 2
    simp [hn', hρtwo]

/-- Connect the two logarithm residues to the Selmer exclusion. The encoding
identifies reduced logarithm coordinates with the local Kummer class. Together
with the two Selmer exclusions, these coordinate identities rule out the
global divisor at a nonzero disk parameter. -/
theorem TwoDescentMaps.excludes_disk_log
    {G L S V : Type*} [AddCommGroup G] [AddCommGroup L] [AddCommGroup S] [AddCommGroup V]
    (M : TwoDescentMaps G L S V) (ρ : O →+* F) (p q : L →+ O)
    (encode : F × F → V) (hzero : encode (0, 0) = 0)
    (hclass : ∀ P : L, M.localClass P = encode (ρ (p P), ρ (q P)))
    (D : G) {m : ℕ} {c L₁ L₂ : O} (hc : ρ c ≠ 0)
    (h₁ : p (M.localize D) = 2 ^ (m - 1) * L₁)
    (h₂ : q (M.localize D) = 2 ^ (m - 1) * L₂)
    (r₁ : ρ L₁ = ρ c) (r₂ : ρ L₂ = if m = 1 then (ρ c) ^ 2 else 0)
    (hA : encode (ρ c, (ρ c) ^ 2) ∉ Set.range M.restrict)
    (hB : encode (ρ c, 0) ∉ Set.range M.restrict) : False := by
  have hv : ρ L₁ ≠ 0 := r₁.trans_ne hc
  apply M.contradicts_finite_depth D hA hB
  · intro n P hP
    obtain ⟨_, hr⟩ := dyadic_half_residues ρ p q h₁ h₂ hv hP
    rw [hclass, hr, r₁, r₂]
    by_cases h : n = m - 1
    · by_cases h' : m = 1 <;> simp [h, h']
    · simp [h, hzero]
  · refine ⟨(m - 1) + 1, ?_⟩
    intro P hP
    have hn := (dyadic_half_residues ρ p q h₁ h₂ hv hP).1
    omega

end Proofs.Beal
