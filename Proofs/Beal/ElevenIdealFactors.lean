module

public import Proofs.Beal.ElevenConjugates
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairwise coprimality of the five quadratic factors in the eleventh-power descent

The trace differences multiply to 121. A prime common to two factors must
therefore divide 11 or one of the two original summands' bases. Bézout
coprimality excludes all of these for a primitive solution away from 11.
-/

@[expose] public section

namespace Proofs.Beal

variable {R : Type*} [CommRing R]

/-- The five real conjugates indexed by representatives of (ℤ/11ℤ)ˣ/{±1}. -/
def elevenTraceAt (t : R) : Fin 5 → R :=
  ![t, t^2-2, t^3-3*t, t^4-4*t^2+2, t^5-5*t^3+5*t]

/-- The product of the ten trace differences in their chosen order. -/
def elevenVandermonde (v : Fin 5 → R) : R :=
  ∏ i, ∏ j, if i < j then v i - v j else 1

theorem elevenVandermonde_eq {t : R} (ht : elevenTracePolynomial t = 0) :
    elevenVandermonde (elevenTraceAt t) = 121 := by
  unfold elevenTracePolynomial at ht
  simp +decide [elevenVandermonde, Fin.prod_univ_succ, elevenTraceAt]
  grobner

private theorem traceDiff_dvd_vandermonde (v : Fin 5 → R) {i j : Fin 5} (hij : i < j) :
    v i - v j ∣ elevenVandermonde v := by
  let f (i j : Fin 5) : R := if i < j then v i - v j else 1
  have h₁ := Finset.dvd_prod_of_mem (f := f i) (Finset.mem_univ j)
  have h₂ := Finset.dvd_prod_of_mem (f := fun k => ∏ l, f k l) (Finset.mem_univ i)
  simpa [f, hij, elevenVandermonde] using dvd_trans h₁ h₂

/-- The square of the trace Vandermonde is the discriminant of the power basis. -/
theorem elevenTrace_discriminant {t : R} (ht : elevenTracePolynomial t = 0) :
    (elevenVandermonde (elevenTraceAt t))^2 = (11 : R)^4 := by
  rw [elevenVandermonde_eq ht]
  norm_num

/-- The quadratic factor corresponding to one conjugate trace. -/
def elevenQuadratic (t a b : R) (i : Fin 5) : R :=
  a^2 + b^2 + elevenTraceAt t i*(a*b)

theorem prod_elevenQuadratic (t a b : R) :
    ∏ i, elevenQuadratic t a b i = elevenTraceProduct t (a^2+b^2) (a*b) := by
  simp [Fin.prod_univ_succ, elevenQuadratic, elevenTraceAt, elevenTraceProduct, mul_assoc]

private theorem quadratic_coprime_ab {t a b : R} (hab : IsCoprime a b) (i : Fin 5) :
    IsCoprime (elevenQuadratic t a b i) (a*b) := by
  apply IsCoprime.mul_right
  · rw [show elevenQuadratic t a b i = b^2 + a*(a + elevenTraceAt t i*b) by
      unfold elevenQuadratic; ring]
    exact hab.symm.pow_left.add_mul_left_left _
  · rw [show elevenQuadratic t a b i = a^2 + b*(b + elevenTraceAt t i*a) by
      unfold elevenQuadratic; ring]
    exact hab.pow_left.add_mul_left_left _

/-- Two distinct quadratic factors are coprime when the original bases are
coprime and their sum of eleventh powers is coprime to 11. -/
theorem elevenQuadratic_pairwise {t a b c : R} (ht : elevenTracePolynomial t = 0)
    (hab : IsCoprime a b) (hc : IsCoprime c (11 : R)) (he : a^11+b^11 = c^5) :
    Pairwise (fun i j => IsCoprime (elevenQuadratic t a b i) (elevenQuadratic t a b j)) := by
  have hprod : (a+b) * ∏ i, elevenQuadratic t a b i = c^5 := by
    rw [prod_elevenQuadratic, ← eleven_sum_eq_conjugate_product ht, he]
  have ordered (i j : Fin 5) (hij : i < j) :
      IsCoprime (elevenQuadratic t a b i) (elevenQuadratic t a b j) := by
    have hdiv : elevenQuadratic t a b i ∣ c^5 := by
      rw [← hprod]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    have h₁ : IsCoprime (elevenQuadratic t a b i) (11 : R) :=
      hc.pow_left.of_isCoprime_of_dvd_left hdiv
    have hgap := traceDiff_dvd_vandermonde (elevenTraceAt t) hij
    rw [elevenVandermonde_eq ht, show (121 : R) = 11^2 by norm_num] at hgap
    have hd := (h₁.pow_right.of_isCoprime_of_dvd_right hgap).neg_right
    rw [neg_sub] at hd
    have h := (hd.mul_right (quadratic_coprime_ab hab i)).add_mul_left_right 1
    convert h using 1
    unfold elevenQuadratic
    ring
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (ordered i j) (fun h => (ordered j i h).symm)

/-- Over a Dedekind domain, each quadratic factor generates a fifth power of
an integral ideal once the rational cofactor is a fifth power. -/
theorem elevenQuadratic_ideal_fifth [IsDedekindDomain R] {t a b c v : R}
    (ht : elevenTracePolynomial t = 0) (hab : IsCoprime a b) (hc : IsCoprime c (11 : R))
    (he : a^11+b^11 = c^5) (hv : elevenTraceProduct t (a^2+b^2) (a*b) = v^5) (i : Fin 5) :
    ∃ J : Ideal R, Ideal.span {elevenQuadratic t a b i} = J^5 := by
  let I := fun i => (Ideal.span {elevenQuadratic t a b i} : Ideal R)
  have hpair : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → IsCoprime (I i) (I j) :=
    fun _ _ _ _ hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr
      (elevenQuadratic_pairwise ht hab hc he hij)
  have hall : ∏ j, I j = (Ideal.span {v} : Ideal R)^5 := by
    rw [Ideal.span_singleton_pow, ← hv, ← prod_elevenQuadratic]
    exact Ideal.prod_span_singleton _ _
  exact Finset.exists_eq_pow_of_mul_eq_pow_of_coprime hpair hall i (Finset.mem_univ i)

/-- In a principal ideal ring the ideal fifth power supplies a generator up to
a unit, as needed for the unit sieve. -/
theorem elevenQuadratic_unit_mul_fifth [IsDedekindDomain R] [IsPrincipalIdealRing R]
    {t a b c v : R} (ht : elevenTracePolynomial t = 0) (hab : IsCoprime a b)
    (hc : IsCoprime c (11 : R)) (he : a^11+b^11 = c^5)
    (hv : elevenTraceProduct t (a^2+b^2) (a*b) = v^5) (i : Fin 5) :
    ∃ ε : Rˣ, ∃ w : R, elevenQuadratic t a b i = (ε : R)*w^5 := by
  obtain ⟨J, hJ⟩ := elevenQuadratic_ideal_fifth ht hab hc he hv i
  rw [← Ideal.span_singleton_generator J, Ideal.span_singleton_pow] at hJ
  obtain ⟨ε, hε⟩ := (Ideal.span_singleton_eq_span_singleton.mp hJ).symm
  exact ⟨ε, _, by simpa only [mul_comm] using hε.symm⟩

end Proofs.Beal
