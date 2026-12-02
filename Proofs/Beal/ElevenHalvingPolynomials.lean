module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-! # A polynomial certificate for halving a reduced genus-two divisor

A square root of the signed Mumford polynomial modulo the branch quintic gives
three linear conditions on a quadratic polynomial and a scalar. For each
nonzero solution, divisibility and degree force an exact norm identity.
-/

@[expose] public section

namespace Proofs.Beal.ElevenHalvingPolynomials

open Polynomial

variable {k : Type*} [Field k]

private theorem exact_identity {f u v s a w : k[X]} {b : k}
    (hf : f.Monic) (hdeg : f.natDegree = 5) (hu : u.Monic)
    (hd : u.natDegree = 1 ∨ u.natDegree = 2) (hcop : IsCoprime f u)
    (hv : u ∣ f - v ^ 2) (hs : f ∣ s ^ 2 - (-1) ^ u.natDegree * u)
    (haf : f ∣ a - s * w) (hau : u ∣ a - C b * v)
    (ha : a.natDegree ≤ u.natDegree + 1) (hw : w.natDegree ≤ 2) :
    a ^ 2 - C (b ^ 2) * f = (-1) ^ u.natDegree * u * w ^ 2 := by
  rw [map_pow]
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt
  · apply hcop.mul_dvd
    · obtain ⟨p, hp⟩ := haf
      obtain ⟨q, hq⟩ := hs
      refine ⟨(a + s*w)*p + w^2*q - C b^2, ?_⟩
      linear_combination (a + s*w)*hp + w^2*hq
    · obtain ⟨p, hp⟩ := hau
      obtain ⟨q, hq⟩ := hv
      refine ⟨(a+C b*v)*p - C b^2*q - (-1)^u.natDegree*w^2, ?_⟩
      linear_combination (a+C b*v)*hp - C b^2*hq
  · rw [natDegree_mul hf.ne_zero hu.ne_zero, hdeg]
    have hsign : (((-1 : k[X]) ^ u.natDegree) * u * w^2).natDegree ≤
        u.natDegree + 2*w.natDegree := by
      apply natDegree_mul_le.trans
      have := natDegree_mul_le (p := (-1 : k[X]) ^ u.natDegree) (q := u)
      simp only [natDegree_pow, natDegree_neg, natDegree_one, mul_zero, zero_add] at this
      rw [natDegree_pow]
      omega
    have hb : (C b^2 * f).natDegree ≤ 5 := by
      apply natDegree_mul_le.trans
      rw [← map_pow, natDegree_C, hdeg]
    have h₁ := natDegree_sub_le (a^2) (C b^2 * f)
    have h₂ := natDegree_sub_le (a^2 - C b^2 * f) ((-1)^u.natDegree * u * w^2)
    rw [natDegree_pow] at h₁
    omega

private theorem linear_solution (f u v s : k[X]) (hf : f.Monic) (hdeg : f.natDegree = 5)
    (hu : u.Monic) (hd : u.natDegree = 1 ∨ u.natDegree = 2) :
    ∃ (w : k[X]) (b : k), (w = 0 → b ≠ 0) ∧ w.natDegree ≤ 2 ∧
      ((s*w) %ₘ f).natDegree ≤ u.natDegree + 1 ∧ u ∣ (s*w) %ₘ f - C b*v := by
  classical
  let D := (degreeLT k 3) × k
  let W : D →ₗ[k] k[X] := (degreeLT k 3).subtype.comp (LinearMap.fst k _ _)
  let B : D →ₗ[k] k := LinearMap.snd k _ _
  let A := (modByMonicHom f).comp ((LinearMap.mulLeft k s).comp W)
  let R := (modByMonicHom u).comp (A - B.smulRight v)
  let first := (lcoeff k 4).comp A
  let middle := if u.natDegree = 1 then (lcoeff k 3).comp A else (lcoeff k 1).comp R
  let last := (lcoeff k 0).comp R
  let T := first.prod (middle.prod last)
  have hrank : Module.finrank k (degreeLT k 3) = 3 := by
    simpa using Module.finrank_eq_card_basis (degreeLT.basis k 3)
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp [D, Module.finrank_prod, hrank])
  obtain ⟨⟨w,b⟩, ht, hwb⟩ := (LinearMap.ker T).ne_bot_iff.mp hker
  let a := (s * (w : k[X])) %ₘ f
  let r := (a - C b * v) %ₘ u
  have hr : R (w,b) = r := by
    change (a - b • v) %ₘ u = r
    rw [smul_eq_C_mul]
  have he := LinearMap.mem_ker.mp ht
  have ha4 : a.coeff 4 = 0 := congrArg Prod.fst he
  have hr0 : r.coeff 0 = 0 := by
    rw [← hr]
    exact congrArg (fun z ↦ z.2.2) he
  have hm : middle (w,b) = 0 := congrArg (fun z ↦ z.2.1) he
  have ha3 (hd₁ : u.natDegree = 1) : a.coeff 3 = 0 := by
    rw [show middle = (lcoeff k 3).comp A by simp [middle, hd₁]] at hm
    exact hm
  have hr1 (hd₂ : u.natDegree = 2) : r.coeff 1 = 0 := by
    rw [← hr]
    rw [show middle = (lcoeff k 1).comp R by simp [middle, hd₂]] at hm
    exact hm
  have hf₁ : f ≠ 1 := by intro h; simp [h] at hdeg
  have hu₁ : u ≠ 1 := by intro h; simp [h] at hd
  have hda : a.natDegree < 5 := hdeg ▸ natDegree_modByMonic_lt _ hf hf₁
  have hdr : r.natDegree < u.natDegree := natDegree_modByMonic_lt _ hu hu₁
  refine ⟨w,b, fun hw hb ↦ hwb (Prod.ext (Subtype.ext hw) hb), ?_, ?_, ?_⟩
  · by_cases hw : (w : k[X]) = 0
    · simp [hw]
    · have := (natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp w.2)
      omega
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases h : a.natDegree < n
    · exact coeff_eq_zero_of_natDegree_lt h
    · rcases hd with h₁ | h₂
      · rcases (by omega : n = 3 ∨ n = 4) with rfl | rfl
        · exact ha3 h₁
        · exact ha4
      · have : n = 4 := by omega
        simpa [this] using ha4
  · apply (modByMonic_eq_zero_iff_dvd hu).mp
    change r = 0
    ext n
    rw [coeff_zero]
    by_cases h : r.natDegree < n
    · exact coeff_eq_zero_of_natDegree_lt h
    · rcases hd with h₁ | h₂
      · have : n = 0 := by omega
        simpa [this] using hr0
      · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · exact hr0
        · exact hr1 h₂

/-- A square signed value yields a nonzero polynomial norm certificate, over the base field. -/
theorem exists_halving_certificate {f u v s : k[X]} (hf : f.Monic) (hirr : Irreducible f)
    (hdeg : f.natDegree = 5) (hu : u.Monic) (hd : u.natDegree = 1 ∨ u.natDegree = 2)
    (hv : u ∣ f - v ^ 2) (hs : f ∣ s ^ 2 - (-1)^u.natDegree * u) :
    ∃ (w a : k[X]) (b : k), w ≠ 0 ∧ w.natDegree ≤ 2 ∧ a ≠ 0 ∧
      a.natDegree ≤ u.natDegree + 1 ∧ f ∣ a - s*w ∧ u ∣ a - C b*v ∧
      a^2 - C (b^2)*f = (-1)^u.natDegree*u*w^2 := by
  have hfu : ¬ f ∣ u := fun h ↦ hu.ne_zero <| eq_zero_of_dvd_of_natDegree_lt h (by omega)
  have hcop := (hirr.isCoprime_or_dvd u).resolve_right hfu
  have huv : ¬ u ∣ v := by
    intro h
    have hdvd : u ∣ f := by
      simpa using dvd_add hv (dvd_pow h (by decide : 2 ≠ 0))
    have := natDegree_eq_zero_of_isUnit (hcop.symm.isUnit_of_dvd hdvd)
    omega
  obtain ⟨w,b,hwb,hwdeg,hadeg,hau⟩ := linear_solution f u v s hf hdeg hu hd
  let a := (s*w) %ₘ f
  have haf : f ∣ a - s*w := dvd_modByMonic_sub _ _
  have hw : w ≠ 0 := by
    intro hw
    have hb := hwb hw
    have h : u ∣ C b*v := by simpa [hw] using hau
    apply huv
    have := dvd_mul_of_dvd_right h (C b⁻¹)
    simpa [← mul_assoc, ← C_mul, hb] using this
  have heq := exact_identity hf hdeg hu hd hcop hv hs haf hau hadeg hwdeg
  refine ⟨w,a,b,hw,hwdeg,?_,hadeg,haf,hau,heq⟩
  intro ha
  have hdiv : f ∣ (-1)^u.natDegree*u*w^2 := by rw [← heq, ha]; simp
  rcases hirr.prime.dvd_mul.mp hdiv with h | h
  · rcases hirr.prime.dvd_mul.mp h with h | h
    · exact hirr.not_isUnit (isUnit_of_dvd_unit h (isUnit_neg_one.pow _))
    · exact hfu h
  · exact hw (eq_zero_of_dvd_of_natDegree_lt (hirr.prime.dvd_of_dvd_pow h) (by omega))

end Proofs.Beal.ElevenHalvingPolynomials
