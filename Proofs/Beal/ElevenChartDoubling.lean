module

public import Proofs.Beal.ElevenChartHalving
public import Proofs.Beal.ElevenDyadicCompletion
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.ComputeDegree

/-! # The chart doubling map and its congruences (B69)

Formalizes lemmas L1, L2 and L5 of `attempts/beal/evidence/claude/b67/HALVING.md`.

* **L1 (branch).** In a `2`-adically complete commutative ring `B`, for an element `s` with
  `2 ∣ s ^ m`, the equation `ω² + ω = F` with `F ∈ (2, s)` has exactly one root in `(2, s)`
  (`exists_branch`, `branch_unique`), and `2ω + 1` is a unit (`isUnit_two_mul_add_one`).
  For `B = R[X]/(M)` with `M` monic and `M ≡ X^m (mod 2)` this gives a unique polynomial
  representative `P` of degree `< deg M` with `2 ∣ P(0)` and `M ∣ P² + P − F`
  (`exists_isBranch`, `IsBranch.unique`), compatible with divisors `M' ∣ M`
  (`IsBranch.of_dvd`).
* **L2 (Lipschitz).** If `M ≡ M'` modulo `2^j` then the branches agree modulo `2^j`
  (`IsBranch.lipschitz`).  For the chart quartic `u_e² = (X² − e₁X + e₂)²` this is
  `omega_lipschitz`.
* **L5 (congruences).** With the doubling map defined by the closed formulas (2.5), (2.6) of the
  memo, the order calculus of memo §3 gives (H1) and (H2): `chartDoubling`, an instance of
  `ElevenChartHalving.ChartDoubling`.  The calculus is done abstractly (`chartDoubling_of`)
  for any coefficient functions `ω` that are even at `s⁰` and Lipschitz.

The coordinate ring `R` is any commutative ring that is `2`-adically complete; the last section
specializes to B36's dyadic ring `ElevenDyadicCompletion.Ring` and
`F = π⁻¹((1+s)⁵ − 1)` (`eleven_chartDoubling`, `eleven_halve_coord`).

* **Lemmas 3, 4(a).** The formula-defined `Δ` is the doubling of codex's bridge: with
  `g = a + bW` the interpolation `a + bω_e = (1 + b₁ω₃)u_e²` holds (`interp`), `g` vanishes to
  order two at `(0, −1)` (`interp_conj`), and `N = a² − ab − b²F = s²u_e²(s² − Δ₁s + Δ₂)`
  (`norm_identity`, `eleven_norm_identity`), for every `e ∈ (2R)²`.

* **Interpolation data** (`interpolation_data`, `eleven_interpolation_data`): the branch `W`
  modulo `N` with `W(0) = 0`, `2W + 1` a unit, `a + bW = u_e²·(unit)` modulo `N`,
  `u_e ∣ W − ω_e`, `u_{Δ(e)} ∣ W − ω_{Δ(e)}`: the hypotheses of codex's
  `ElevenChartClassTransport.chartClass_sq_of_interpolation`, over `O` before base change to
  the fraction field.

Not here: memo Lemma 4(b) (the residual zeros lie on the conjugate sheet) and the class identity
`[e]² = [Δ(e)]` (codex's ideal bridge, `ElevenChartIdealIdentity`), which `halve_classes` takes as
its hypothesis `hsq`.
-/

@[expose] public section

namespace Proofs.Beal.ElevenChartDoubling

open Polynomial Ideal ElevenChartHalving

/-! ## L1: the branch in an abstract complete ring -/

section Branch

variable {B : Type*} [CommRing B]

/-- In a `2`-adically complete ring, `1 + x` is a unit as soon as some power of `x` is even. -/
theorem isUnit_one_add_of_dvd_pow [IsAdicComplete (span {(2 : B)}) B] {x : B} {m : ℕ}
    (h : (2 : B) ∣ x ^ m) : IsUnit (1 + x) := by
  have hj : -(-x) ^ m ∈ Ring.jacobson B := by
    apply IsAdicComplete.le_jacobson (span {(2 : B)})
    rw [mem_span_singleton, neg_pow]
    exact dvd_neg.mpr (Dvd.dvd.mul_left h _)
  have hu := Ring.mem_jacobson_iff.mp hj 1
  have e : -(-x) ^ m * 1 + 1 = (1 - -x) * ∑ i ∈ Finset.range m, (-x) ^ i := by
    rw [mul_neg_geom_sum]; ring
  rw [e, sub_neg_eq_add] at hu
  exact isUnit_of_mul_isUnit_left hu

variable (s : B)

/-- Every element of `(2, s)` has an even `m`-th power when `s ^ m` is even. -/
theorem dvd_pow_of_mem {m : ℕ} (hs : (2 : B) ∣ s ^ m) {x : B} (hx : x ∈ span {(2 : B), s}) :
    (2 : B) ∣ x ^ m := by
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
  have h1 : a * 2 + b * s - b * s ∣ (a * 2 + b * s) ^ m - (b * s) ^ m := sub_dvd_pow_sub_pow _ _ _
  rw [add_sub_cancel_right] at h1
  have e : (a * 2 + b * s) ^ m = ((a * 2 + b * s) ^ m - (b * s) ^ m) + b ^ m * s ^ m := by ring
  rw [e]
  exact dvd_add ((Dvd.intro_left _ rfl).trans h1) (hs.mul_left _)

variable [IsAdicComplete (span {(2 : B)}) B]

theorem isUnit_one_add_of_mem {m : ℕ} (hs : (2 : B) ∣ s ^ m) {x : B}
    (hx : x ∈ span {(2 : B), s}) : IsUnit (1 + x) :=
  isUnit_one_add_of_dvd_pow (dvd_pow_of_mem s hs hx)

/-- **Rigidity.** Two elements of `(2, s)` whose values of `ω ↦ ω² + ω` agree modulo `2^j`
agree modulo `2^j`. -/
theorem dvd_sub_of_mem {m : ℕ} (hs : (2 : B) ∣ s ^ m) {ω ω' : B} (hω : ω ∈ span {(2 : B), s})
    (hω' : ω' ∈ span {(2 : B), s}) {j : ℕ} (h : (2 : B) ^ j ∣ (ω ^ 2 + ω) - (ω' ^ 2 + ω')) :
    (2 : B) ^ j ∣ ω - ω' := by
  have hu := isUnit_one_add_of_mem s hs (add_mem hω hω')
  have e : (ω ^ 2 + ω) - (ω' ^ 2 + ω') = (ω - ω') * (1 + (ω + ω')) := by ring
  rw [e] at h
  exact hu.dvd_mul_right.mp h

/-- **Uniqueness of the branch.** -/
theorem branch_unique {m : ℕ} (hs : (2 : B) ∣ s ^ m) {F ω ω' : B} (hω : ω ∈ span {(2 : B), s})
    (hω' : ω' ∈ span {(2 : B), s}) (h : ω ^ 2 + ω = F) (h' : ω' ^ 2 + ω' = F) : ω = ω' := by
  have hu := isUnit_one_add_of_mem s hs (add_mem hω hω')
  have e : (ω - ω') * (1 + (ω + ω')) = 0 := by linear_combination h - h'
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp e)

/-- The two branches `ω` and `−1 − ω` are separated by a unit. -/
theorem isUnit_two_mul_add_one {m : ℕ} (hs : (2 : B) ∣ s ^ m) {ω : B}
    (hω : ω ∈ span {(2 : B), s}) : IsUnit (2 * ω + 1) := by
  have := isUnit_one_add_of_mem s hs (add_mem hω hω)
  rwa [show 1 + (ω + ω) = 2 * ω + 1 by ring] at this

/-- **Existence of the branch** (memo Lemma 1), by the iteration `ω ↦ F − ω²`. -/
theorem exists_branch {m : ℕ} (hs : (2 : B) ∣ s ^ m) {F : B} (hF : F ∈ span {(2 : B), s}) :
    ∃ ω ∈ span {(2 : B), s}, ω ^ 2 + ω = F := by
  set I : Ideal B := span {(2 : B), s} with hI
  let x : ℕ → B := fun k ↦ Nat.rec 0 (fun _ y ↦ F - y ^ 2) k
  have hx0 : x 0 = 0 := rfl
  have hxs : ∀ k, x (k + 1) = F - x k ^ 2 := fun _ ↦ rfl
  have hmem : ∀ k, x k ∈ I := by
    intro k
    induction k with
    | zero => exact I.zero_mem
    | succ k ih => rw [hxs]; exact I.sub_mem hF (by rw [pow_two]; exact I.mul_mem_left _ ih)
  have hstep : ∀ k, x (k + 1) - x k ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa [hxs, hx0] using hF
    | succ k ih =>
      have e : x (k + 2) - x (k + 1) = -((x (k + 1) + x k) * (x (k + 1) - x k)) := by
        rw [hxs (k + 1), hxs k]; ring
      rw [e, pow_succ']
      exact neg_mem (mul_mem_mul (add_mem (hmem (k + 1)) (hmem k)) ih)
  have hfar : ∀ a b, a ≤ b → x b - x a ∈ I ^ (a + 1) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have e : x (b + 1) - x a = (x (b + 1) - x b) + (x b - x a) := by ring
      rw [e]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hstep b)) ih
  have hrad : I ≤ (span {(2 : B)}).radical := by
    rw [hI, span_le]
    intro y hy
    rcases hy with rfl | hy
    · exact le_radical (mem_span_singleton_self _)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨m, mem_span_singleton.mpr hs⟩
  obtain ⟨N, hN⟩ := exists_pow_le_of_le_radical_of_fg hrad
    (Submodule.fg_span (Set.toFinite _))
  have hpow : ∀ k {y : B}, y ∈ I ^ (N * k) → (2 : B) ^ k ∣ y := by
    intro k y hy
    have h1 : I ^ (N * k) ≤ span {(2 : B) ^ k} := by
      rw [pow_mul, ← span_singleton_pow]; exact Ideal.pow_right_mono hN k
    exact mem_span_singleton.mp (h1 hy)
  have hcauchy : ∀ k, (2 : B) ^ k ∣ x (N * (k + 1)) - x (N * k) := fun k ↦
    hpow k (Ideal.pow_le_pow_right (by omega)
      (hfar (N * k) (N * (k + 1)) (Nat.mul_le_mul_left _ (by omega))))
  obtain ⟨L, hL⟩ := exists_limit (fun k ↦ x (N * k)) hcauchy
  refine ⟨L, ?_, ?_⟩
  · have e : L = (L - x (N * 1)) + x (N * 1) := by ring
    rw [e]
    refine add_mem ?_ (hmem _)
    obtain ⟨c, hc⟩ := hL 1
    rw [hc, pow_one]
    exact I.mul_mem_right _ (subset_span (by simp))
  · apply sub_eq_zero.mp
    apply eq_zero_of_forall_dvd
    intro k
    have e : L ^ 2 + L - F = (L - x (N * k)) * (L + x (N * k) + 1)
        - (x (N * k + 1) - x (N * k)) := by
      rw [hxs]; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_right (hL k) _)
      (hpow k (Ideal.pow_le_pow_right (by omega) (hstep _)))

end Branch

/-! ## Completeness of a finite free algebra -/

section Complete

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] (b : Module.Basis ι R A)

theorem two_pow_dvd_iff_repr (k : ℕ) (x : A) :
    (2 : A) ^ k ∣ x ↔ ∀ i, (2 : R) ^ k ∣ b.repr x i := by
  constructor
  · rintro ⟨y, rfl⟩ i
    have e : (2 : A) ^ k * y = ((2 : R) ^ k) • y := by
      rw [Algebra.smul_def, map_pow, map_ofNat]
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Dvd.intro _ rfl
  · intro h
    choose c hc using h
    refine ⟨∑ i, c i • b i, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i, mul_smul, Algebra.smul_def ((2 : R) ^ k), map_pow, map_ofNat]

include b in
/-- A free algebra of finite rank over a `2`-adically complete ring is `2`-adically complete. -/
theorem isAdicComplete_of_basis [IsAdicComplete (span {(2 : R)}) R] :
    IsAdicComplete (span {(2 : A)}) A where
  haus' x hx := by
    have h : ∀ k, (2 : A) ^ k ∣ x := fun k ↦ by
      have := hx k
      rw [smodEq_iff_dvd] at this
      simpa using this
    have h0 : ∀ i, b.repr x i = 0 := fun i ↦
      eq_zero_of_forall_dvd fun k ↦ (two_pow_dvd_iff_repr b k x).mp (h k) i
    rw [← b.sum_repr x]
    simp [h0]
  prec' f hf := by
    have hc : ∀ i k, (2 : R) ^ k ∣ b.repr (f (k + 1)) i - b.repr (f k) i := by
      intro i k
      have h1 := (smodEq_iff_dvd k _ _).mp (hf (Nat.le_succ k))
      have h2 := (two_pow_dvd_iff_repr b k _).mp h1 i
      rw [map_sub, Finsupp.sub_apply] at h2
      rw [← neg_sub]
      exact dvd_neg.mpr h2
    choose L hL using fun i ↦ exists_limit (fun k ↦ b.repr (f k) i) (hc i)
    refine ⟨∑ i, L i • b i, fun k ↦ ?_⟩
    rw [smodEq_iff_dvd, two_pow_dvd_iff_repr b]
    intro i
    rw [map_sub, Finsupp.sub_apply, b.repr_sum_self]
    rw [← neg_sub]
    exact dvd_neg.mpr (hL i k)

end Complete

/-! ## L1 and L2 for `R[X]/(M)`, on polynomial representatives -/

section Poly

variable {R : Type*} [CommRing R]

/-- `P` is the branch modulo `M`: the representative of degree `< deg M` of the root of
`ω² + ω = F` in `R[X]/(M)` that lies in the ideal `(2, X)`. -/
def IsBranch (M F P : R[X]) : Prop :=
  P.degree < M.degree ∧ (2 : R) ∣ P.coeff 0 ∧ M ∣ P ^ 2 + P - F

variable {M : R[X]} {m : ℕ}

theorem two_dvd_coeff_zero (hM2 : C 2 ∣ M - X ^ m) (hm : m ≠ 0) : (2 : R) ∣ M.coeff 0 := by
  have := (C_dvd_iff_dvd_coeff _ _).mp hM2 0
  simpa [coeff_X_pow, Ne.symm hm] using this

theorem root_pow_dvd (hM2 : C 2 ∣ M - X ^ m) :
    (2 : AdjoinRoot M) ∣ AdjoinRoot.root M ^ m := by
  obtain ⟨p, hp⟩ := hM2
  refine ⟨-AdjoinRoot.mk M p, ?_⟩
  have h : AdjoinRoot.mk M (M - X ^ m) = AdjoinRoot.mk M (C 2 * p) := by rw [hp]
  simp only [map_sub, AdjoinRoot.mk_self, map_pow, AdjoinRoot.mk_X, map_mul, map_ofNat] at h
  linear_combination -h

theorem mk_mem_of_coeff {P : R[X]} (hP : (2 : R) ∣ P.coeff 0) :
    AdjoinRoot.mk M P ∈ span {(2 : AdjoinRoot M), AdjoinRoot.root M} := by
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := P)
  obtain ⟨c, hc⟩ := hP
  have e : P = C 2 * C c + X * q := by rw [← hq, ← C_mul, ← hc]; ring
  have h2 : AdjoinRoot.mk M (C 2) = 2 := by
    rw [AdjoinRoot.mk_C]; exact map_ofNat (AdjoinRoot.of M) 2
  rw [e, map_add, map_mul, map_mul, AdjoinRoot.mk_X, h2]
  exact add_mem (Ideal.mul_mem_right _ _ (subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (subset_span (by simp)))

theorem coeff_zero_dvd_of_mem (hM : M.Monic) (hM2 : C 2 ∣ M - X ^ m) (hm : m ≠ 0)
    {x : AdjoinRoot M} (hx : x ∈ span {(2 : AdjoinRoot M), AdjoinRoot.root M}) :
    (2 : R) ∣ (AdjoinRoot.modByMonicHom hM x).coeff 0 := by
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
  have h1 : a * 2 = (2 : R) • a := by rw [Algebra.smul_def, map_ofNat, mul_comm]
  rw [map_add, h1, map_smul, smul_eq_C_mul, coeff_add, coeff_C_mul]
  refine dvd_add (Dvd.intro _ rfl) ?_
  rw [← AdjoinRoot.mk_X, ← map_mul, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_sub_mul_div _ M,
    coeff_sub, mul_coeff_zero, mul_coeff_zero, coeff_X_zero, mul_zero, zero_sub]
  exact dvd_neg.mpr ((two_dvd_coeff_zero hM2 hm).mul_right _)

variable [IsAdicComplete (span {(2 : R)}) R]

theorem isAdicComplete_adjoinRoot (hM : M.Monic) :
    IsAdicComplete (span {(2 : AdjoinRoot M)}) (AdjoinRoot M) :=
  isAdicComplete_of_basis (AdjoinRoot.powerBasisAux' hM)

variable [Nontrivial R]

/-- **L1, existence.** For `M` monic with `M ≡ X^m (mod 2)`, `m ≥ 1`, and `F(0)` even, the
branch modulo `M` exists. -/
theorem exists_isBranch (hM : M.Monic) (hM2 : C 2 ∣ M - X ^ m) (hm : m ≠ 0) {F : R[X]}
    (hF : (2 : R) ∣ F.coeff 0) : ∃ P, IsBranch M F P := by
  have := isAdicComplete_adjoinRoot hM
  obtain ⟨ω, hω, hroot⟩ :=
    exists_branch (AdjoinRoot.root M) (root_pow_dvd hM2) (mk_mem_of_coeff (M := M) hF)
  refine ⟨AdjoinRoot.modByMonicHom hM ω, ?_, coeff_zero_dvd_of_mem hM hM2 hm hω, ?_⟩
  · obtain ⟨P', rfl⟩ := AdjoinRoot.mk_surjective ω
    rw [AdjoinRoot.modByMonicHom_mk]
    exact degree_modByMonic_lt _ hM
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_add, map_pow, AdjoinRoot.mk_leftInverse hM ω, hroot,
      sub_self]

omit [Nontrivial R] in
/-- **L1 in the quotient**, in the form used by `ElevenChartIdealIdentity.splitQuotientEquiv`:
a root `w` of `w² + w = F` in `R[X]/(M)` lying in `(2, X)`, separated from `−1 − w` by a unit. -/
theorem exists_sheet_root (hM : M.Monic) (hM2 : C 2 ∣ M - X ^ m) {F : R[X]}
    (hF : (2 : R) ∣ F.coeff 0) :
    ∃ w : AdjoinRoot M, w ^ 2 + w = AdjoinRoot.mk M F ∧ IsUnit (2 * w + 1) ∧
      w ∈ span {(2 : AdjoinRoot M), AdjoinRoot.root M} := by
  have := isAdicComplete_adjoinRoot hM
  obtain ⟨ω, hω, hroot⟩ :=
    exists_branch (AdjoinRoot.root M) (root_pow_dvd hM2) (mk_mem_of_coeff (M := M) hF)
  exact ⟨ω, hroot, isUnit_two_mul_add_one _ (root_pow_dvd hM2) hω, hω⟩

/-- **L2, Lipschitz.** If `M' ≡ M` modulo `2^j` (coefficientwise) then the branches modulo `M`
and `M'` agree modulo `2^j`. -/
theorem IsBranch.lipschitz (hM : M.Monic) (hM2 : C 2 ∣ M - X ^ m) {M' F P P' : R[X]}
    (hP : IsBranch M F P) (hP' : IsBranch M' F P') (hdeg : M'.degree = M.degree) {j : ℕ}
    (hdiff : C ((2 : R) ^ j) ∣ M' - M) : C ((2 : R) ^ j) ∣ P' - P := by
  have := isAdicComplete_adjoinRoot hM
  have hx := mk_mem_of_coeff (M := M) hP.2.1
  have hx' := mk_mem_of_coeff (M := M) hP'.2.1
  obtain ⟨q, hq⟩ := hP'.2.2
  obtain ⟨r, hr⟩ := hP.2.2
  obtain ⟨t, ht⟩ := hdiff
  have key : (P' ^ 2 + P') - (P ^ 2 + P) = C ((2 : R) ^ j) * (t * q) + M * (q - r) := by
    linear_combination hq - hr + q * ht
  have h1 : (2 : AdjoinRoot M) ^ j ∣
      (AdjoinRoot.mk M P' ^ 2 + AdjoinRoot.mk M P') - (AdjoinRoot.mk M P ^ 2 + AdjoinRoot.mk M P) := by
    have e := congrArg (AdjoinRoot.mk M) key
    simp only [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero,
      map_ofNat] at e
    rw [e]
    exact Dvd.intro _ rfl
  obtain ⟨y, hy⟩ := dvd_sub_of_mem (AdjoinRoot.root M) (root_pow_dvd hM2) hx' hx h1
  have hlt : (P' - P).degree < M.degree :=
    (degree_sub_le _ _).trans_lt (max_lt (hdeg ▸ hP'.1) hP.1)
  have e1 : AdjoinRoot.modByMonicHom hM (AdjoinRoot.mk M P' - AdjoinRoot.mk M P) = P' - P := by
    rw [← map_sub, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hM).mpr hlt]
  have e2 : (2 : AdjoinRoot M) ^ j * y = ((2 : R) ^ j) • y := by
    rw [Algebra.smul_def, map_pow, map_ofNat]
  rw [← e1, hy, e2, map_smul, smul_eq_C_mul]
  exact Dvd.intro _ rfl

/-- **L1, uniqueness.** -/
theorem IsBranch.unique (hM : M.Monic) (hM2 : C 2 ∣ M - X ^ m) {F P P' : R[X]}
    (hP : IsBranch M F P) (hP' : IsBranch M F P') : P = P' := by
  have h : ∀ j : ℕ, ∀ i, (2 : R) ^ j ∣ (P' - P).coeff i := fun j ↦
    (C_dvd_iff_dvd_coeff _ _).mp (hP.lipschitz hM hM2 hP' rfl (by simp))
  have h0 : P' - P = 0 := by
    ext i
    rw [coeff_zero]; exact eq_zero_of_forall_dvd fun j ↦ h j i
  exact (sub_eq_zero.mp h0).symm

omit [IsAdicComplete (span {(2 : R)}) R] in
/-- **L1, compatibility.** The branch modulo `M` reduces to the branch modulo any monic divisor
`M' ≡ X^m' (mod 2)`. -/
theorem IsBranch.of_dvd {M' F P : R[X]} {m' : ℕ} (hM' : M'.Monic) (hM2' : C 2 ∣ M' - X ^ m')
    (hm' : m' ≠ 0) (hdvd : M' ∣ M) (hP : IsBranch M F P) : IsBranch M' F (P %ₘ M') := by
  refine ⟨degree_modByMonic_lt _ hM', ?_, ?_⟩
  · rw [← AdjoinRoot.modByMonicHom_mk hM']
    exact coeff_zero_dvd_of_mem hM' hM2' hm' (mk_mem_of_coeff hP.2.1)
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_add, map_pow, ← AdjoinRoot.modByMonicHom_mk hM',
      AdjoinRoot.mk_leftInverse hM', ← map_pow, ← map_add, ← map_sub, AdjoinRoot.mk_eq_zero]
    exact hdvd.trans hP.2.2

end Poly

/-! ## The chart quartic `u_e²` and its branch `ω_e` -/

section Chart

variable {R : Type*} [CommRing R]

/-- `u_e = s² − e₁ s + e₂`. -/
noncomputable def chartU (e₁ e₂ : R) : R[X] := X ^ 2 - C e₁ * X + C e₂

/-- `u_e²`, the modulus of the branch `ω_e`. -/
noncomputable def quartic (e₁ e₂ : R) : R[X] := chartU e₁ e₂ ^ 2

theorem chartU_monic (e₁ e₂ : R) : (chartU e₁ e₂).Monic := by
  unfold chartU; monicity!

theorem quartic_monic (e₁ e₂ : R) : (quartic e₁ e₂).Monic := (chartU_monic e₁ e₂).pow 2

theorem quartic_degree [Nontrivial R] (e₁ e₂ : R) : (quartic e₁ e₂).degree = 4 := by
  rw [degree_eq_natDegree (quartic_monic e₁ e₂).ne_zero]
  have : (quartic e₁ e₂).natDegree = 4 := by unfold quartic chartU; compute_degree!
  rw [this]; rfl

theorem two_dvd_quartic_sub {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁) (h₂ : (2 : R) ∣ e₂) :
    C 2 ∣ quartic e₁ e₂ - X ^ 4 := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨(-C a * X + C b) * (2 * X ^ 2 - C (2 * a) * X + C (2 * b)), by
    simp only [quartic, chartU, map_mul, map_ofNat]; ring⟩

theorem quartic_sub_dvd {e₁ e₂ e₁' e₂' : R} {j : ℕ} (h₁ : (2 : R) ^ j ∣ e₁' - e₁)
    (h₂ : (2 : R) ^ j ∣ e₂' - e₂) : C ((2 : R) ^ j) ∣ quartic e₁' e₂' - quartic e₁ e₂ := by
  obtain ⟨d₁, hd₁⟩ := h₁
  obtain ⟨d₂, hd₂⟩ := h₂
  obtain rfl : e₁' = e₁ + 2 ^ j * d₁ := by linear_combination hd₁
  obtain rfl : e₂' = e₂ + 2 ^ j * d₂ := by linear_combination hd₂
  exact ⟨(-C d₁ * X + C d₂) * (2 * chartU e₁ e₂ + C ((2 : R) ^ j) * (-C d₁ * X + C d₂)), by
    simp only [quartic, chartU, map_add, map_mul, map_pow, map_ofNat]; ring⟩

variable [IsAdicComplete (span {(2 : R)}) R] [Nontrivial R] (F : R[X])

/-- The branch `ω_e` of `W² + W = F` modulo `u_e²`, as a polynomial of degree `< 4`
(junk value `0` when the branch does not exist, e.g. outside `(2R)²`). -/
noncomputable def omega (e₁ e₂ : R) : R[X] :=
  open Classical in if h : ∃ P, IsBranch (quartic e₁ e₂) F P then h.choose else 0

variable {F}

theorem omega_isBranch (hF : (2 : R) ∣ F.coeff 0) {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁)
    (h₂ : (2 : R) ∣ e₂) : IsBranch (quartic e₁ e₂) F (omega F e₁ e₂) := by
  have h : ∃ P, IsBranch (quartic e₁ e₂) F P :=
    exists_isBranch (quartic_monic e₁ e₂) (two_dvd_quartic_sub h₁ h₂) (by norm_num) hF
  simp only [omega, h, ↓reduceDIte]
  exact h.choose_spec

/-- `ω_e` is the only branch modulo `u_e²`. -/
theorem omega_unique (hF : (2 : R) ∣ F.coeff 0) {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁)
    (h₂ : (2 : R) ∣ e₂) {P : R[X]} (hP : IsBranch (quartic e₁ e₂) F P) : P = omega F e₁ e₂ :=
  hP.unique (quartic_monic e₁ e₂) (two_dvd_quartic_sub h₁ h₂) (omega_isBranch hF h₁ h₂)

/-- **L2 for the chart**: `e ↦ ω_e` is `1`-Lipschitz on `(2R)²`, coefficientwise. -/
theorem omega_lipschitz (hF : (2 : R) ∣ F.coeff 0) {e₁ e₂ e₁' e₂' : R} (h₁ : (2 : R) ∣ e₁)
    (h₂ : (2 : R) ∣ e₂) (h₁' : (2 : R) ∣ e₁') (h₂' : (2 : R) ∣ e₂') {j : ℕ}
    (hd₁ : (2 : R) ^ j ∣ e₁' - e₁) (hd₂ : (2 : R) ^ j ∣ e₂' - e₂) (i : ℕ) :
    (2 : R) ^ j ∣ (omega F e₁' e₂').coeff i - (omega F e₁ e₂).coeff i := by
  have h := IsBranch.lipschitz (quartic_monic e₁ e₂) (two_dvd_quartic_sub h₁ h₂)
    (omega_isBranch hF h₁ h₂) (omega_isBranch hF h₁' h₂')
    (by rw [quartic_degree, quartic_degree]) (quartic_sub_dvd hd₁ hd₂)
  have := (C_dvd_iff_dvd_coeff _ _).mp h i
  rwa [coeff_sub] at this

end Chart

/-! ## L5: the order calculus of memo §3 -/

section Calculus

variable {R : Type*} [CommRing R]

theorem dvd_mul_of_pow {a b c : ℕ} {x y : R} (ha : (2 : R) ^ a ∣ x) (hb : (2 : R) ^ b ∣ y)
    (h : c ≤ a + b) : (2 : R) ^ c ∣ x * y :=
  (pow_dvd_pow 2 h).trans (by rw [pow_add]; exact mul_dvd_mul ha hb)

theorem dvd_of_pow_le {a c : ℕ} {x : R} (ha : (2 : R) ^ a ∣ x) (h : c ≤ a) : (2 : R) ^ c ∣ x :=
  (pow_dvd_pow 2 h).trans ha

/-- Order `0` for a pair of values `(φ(e), φ(e'))`: the difference lies in `2^j`. -/
def Lip (j : ℕ) (x x' : R) : Prop := (2 : R) ^ j ∣ x' - x

/-- Order `k + 1` for a pair of values `(φ(e), φ(e'))` (memo §3, with `e ∈ (2ⁿ)²` and
`e' − e ∈ (2ʲ)²`): `φ(e) ∈ 2^(n(k+1))` and `φ(e') − φ(e) ∈ 2^(j+nk)`. -/
def ChartOrd (n j k : ℕ) (x x' : R) : Prop :=
  (2 : R) ^ (n * (k + 1)) ∣ x ∧ (2 : R) ^ (j + n * k) ∣ x' - x

variable {n j k l m : ℕ} {x x' y y' : R}

theorem mul_sub_mul (x x' y y' : R) : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by ring

namespace Lip

theorem const (j : ℕ) (c : R) : Lip j c c := by simp [Lip]

theorem add (hx : Lip j x x') (hy : Lip j y y') : Lip j (x + y) (x' + y') := by
  unfold Lip at *
  rw [show x' + y' - (x + y) = (x' - x) + (y' - y) by ring]
  exact dvd_add hx hy

theorem sub (hx : Lip j x x') (hy : Lip j y y') : Lip j (x - y) (x' - y') := by
  unfold Lip at *
  rw [show x' - y' - (x - y) = (x' - x) - (y' - y) by ring]
  exact dvd_sub hx hy

theorem mul (hx : Lip j x x') (hy : Lip j y y') : Lip j (x * y) (x' * y') := by
  unfold Lip at *
  rw [mul_sub_mul]
  exact dvd_add (hx.mul_right _) (hy.mul_left _)

theorem inverse (hx : Lip j x x') (hu : IsUnit x) (hu' : IsUnit x') :
    Lip j (Ring.inverse x) (Ring.inverse x') := by
  unfold Lip at *
  have h1 := Ring.inverse_mul_cancel x hu
  have h2 := Ring.mul_inverse_cancel x' hu'
  have e : Ring.inverse x' - Ring.inverse x = -(Ring.inverse x * Ring.inverse x' * (x' - x)) := by
    linear_combination (-Ring.inverse x') * h1 + Ring.inverse x * h2
  rw [e]
  exact (hx.mul_left _).neg_right

end Lip

namespace ChartOrd

theorem val' (hjn : n ≤ j) (h : ChartOrd n j k x x') : (2 : R) ^ (n * (k + 1)) ∣ x' := by
  have e : x' = x + (x' - x) := by ring
  rw [e]
  exact dvd_add h.1 (dvd_of_pow_le h.2 (by rw [Nat.mul_succ]; omega))

theorem toLip (h : ChartOrd n j k x x') : Lip j x x' := dvd_of_pow_le h.2 (by omega)

theorem mono (h : ChartOrd n j k x x') (hk : m ≤ k) : ChartOrd n j m x x' :=
  ⟨dvd_of_pow_le h.1 (Nat.mul_le_mul_left _ (by omega)),
    dvd_of_pow_le h.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)⟩

theorem add (hx : ChartOrd n j k x x') (hy : ChartOrd n j k y y') : ChartOrd n j k (x + y) (x' + y') :=
  ⟨dvd_add hx.1 hy.1, by
    rw [show x' + y' - (x + y) = (x' - x) + (y' - y) by ring]; exact dvd_add hx.2 hy.2⟩

theorem sub (hx : ChartOrd n j k x x') (hy : ChartOrd n j k y y') : ChartOrd n j k (x - y) (x' - y') :=
  ⟨dvd_sub hx.1 hy.1, by
    rw [show x' - y' - (x - y) = (x' - x) - (y' - y) by ring]; exact dvd_sub hx.2 hy.2⟩

theorem neg (hx : ChartOrd n j k x x') : ChartOrd n j k (-x) (-x') :=
  ⟨hx.1.neg_right, by rw [show -x' - -x = -(x' - x) by ring]; exact hx.2.neg_right⟩

theorem mulLip (hx : ChartOrd n j k x x') (hy : Lip j y y') : ChartOrd n j k (x * y) (x' * y') :=
  ⟨hx.1.mul_right _, by
    rw [mul_sub_mul]
    exact dvd_add (hx.2.mul_right _) (dvd_mul_of_pow hx.1 hy (by rw [Nat.mul_succ]; omega))⟩

theorem lipMul (hx : Lip j x x') (hy : ChartOrd n j k y y') : ChartOrd n j k (x * y) (x' * y') := by
  rw [mul_comm x, mul_comm x']; exact hy.mulLip hx

/-- Orders add: `(k+1) + (l+1) = (k+l+1) + 1`; any smaller target order is allowed. -/
theorem mul (hjn : n ≤ j) (hx : ChartOrd n j k x x') (hy : ChartOrd n j l y y') (hm : m ≤ k + l + 1) :
    ChartOrd n j m (x * y) (x' * y') :=
  ChartOrd.mono (k := k + l + 1)
    ⟨dvd_mul_of_pow hx.1 hy.1 (le_of_eq (by ring)), by
      rw [mul_sub_mul]
      exact dvd_add (dvd_mul_of_pow hx.2 (hy.val' hjn) (le_of_eq (by ring)))
        (dvd_mul_of_pow hx.1 hy.2 (le_of_eq (by ring)))⟩ hm

theorem sq (hjn : n ≤ j) (hx : ChartOrd n j k x x') (hm : m ≤ k + k + 1) :
    ChartOrd n j m (x ^ 2) (x' ^ 2) := by
  rw [pow_two, pow_two]; exact hx.mul hjn hx hm

end ChartOrd

theorem Lip.lipMul (hx : Lip j x x') (hy : ChartOrd n j k y y') : ChartOrd n j k (x * y) (x' * y') :=
  ChartOrd.lipMul hx hy

/-- Arithmetic on exponents. -/
local macro "expo" : tactic => `(tactic| first | omega | (ring_nf; omega) | nlinarith)

/-! ### The closed formulas (2.5), (2.6) for an abstract branch

`ω e₁ e₂ i` stands for the coefficient `ωᵢ` of the branch `ω_e`, and `w₁ = f₁`, `f₄`, `f₅` for
coefficients of `F`. -/

section Formulas

variable (ω : R → R → ℕ → R) (w₁ f₄ f₅ : R)

/-- The determinant `D` of the linear system (2.1), (2.2). -/
def det (e₁ e₂ : R) : R :=
  (1 + ω e₁ e₂ 0) * (1 + ω e₁ e₂ 0 + 2 * e₁ * e₂ * ω e₁ e₂ 3) +
    e₂ ^ 2 * ω e₁ e₂ 3 * (w₁ + ω e₁ e₂ 1)

/-- `b₀ = e₂²(1 + ω₀)/D` (Cramer). -/
noncomputable def coefB₀ (e₁ e₂ : R) : R :=
  e₂ ^ 2 * (1 + ω e₁ e₂ 0) * Ring.inverse (det ω w₁ e₁ e₂)

/-- `b₁ = −e₂(2e₁(1 + ω₀) + e₂(w₁ + ω₁))/D` (Cramer). -/
noncomputable def coefB₁ (e₁ e₂ : R) : R :=
  -(e₂ * (2 * e₁ * (1 + ω e₁ e₂ 0) + e₂ * (w₁ + ω e₁ e₂ 1))) * Ring.inverse (det ω w₁ e₁ e₂)

noncomputable def rho₂ (e₁ e₂ : R) : R :=
  coefB₀ ω w₁ e₁ e₂ * ω e₁ e₂ 2 + coefB₁ ω w₁ e₁ e₂ * ω e₁ e₂ 1

noncomputable def rho₃ (e₁ e₂ : R) : R :=
  coefB₀ ω w₁ e₁ e₂ * ω e₁ e₂ 3 + coefB₁ ω w₁ e₁ e₂ * ω e₁ e₂ 2

/-- `γ = β − 1 = b₁ω₃`. -/
noncomputable def gam (e₁ e₂ : R) : R := coefB₁ ω w₁ e₁ e₂ * ω e₁ e₂ 3

/-- `a₃` of (2.4). -/
noncomputable def coefA₃ (e₁ e₂ : R) : R := -2 * e₁ * (1 + gam ω w₁ e₁ e₂) - rho₃ ω w₁ e₁ e₂

/-- `a₂` of (2.3). -/
noncomputable def coefA₂ (e₁ e₂ : R) : R :=
  (e₁ ^ 2 + 2 * e₂) * (1 + gam ω w₁ e₁ e₂) - rho₂ ω w₁ e₁ e₂

/-- `Δ₁` by (2.5). -/
noncomputable def delta₁ (e₁ e₂ : R) : R :=
  -2 * coefA₃ ω w₁ e₁ e₂ - 2 * e₁ + f₅ * coefB₁ ω w₁ e₁ e₂ ^ 2

/-- `Δ₂` by (2.6). -/
noncomputable def delta₂ (e₁ e₂ : R) : R :=
  coefA₃ ω w₁ e₁ e₂ ^ 2 + 2 * coefA₂ ω w₁ e₁ e₂ - 2 * f₅ * coefB₀ ω w₁ e₁ e₂ * coefB₁ ω w₁ e₁ e₂
    - f₄ * coefB₁ ω w₁ e₁ e₂ ^ 2 - 2 * e₁ * delta₁ ω w₁ f₅ e₁ e₂ - e₁ ^ 2 - 2 * e₂

/-- The order-`2` part of `Δ₁ − 2e₁`, halved. -/
noncomputable def X₁ (e₁ e₂ : R) : R := 2 * e₁ * gam ω w₁ e₁ e₂ + rho₃ ω w₁ e₁ e₂

/-- The order-`≥ 3` part of `Δ₁ − 2e₁`. -/
noncomputable def Y₁ (e₁ e₂ : R) : R := f₅ * coefB₁ ω w₁ e₁ e₂ ^ 2

/-- The order-`≥ 3` part `T` of `Δ₂ − 2e₂ − e₁²` (memo (2.7)). -/
noncomputable def Y₂ (e₁ e₂ : R) : R :=
  4 * e₁ ^ 2 * gam ω w₁ e₁ e₂ ^ 2 + 4 * e₁ * gam ω w₁ e₁ e₂ * rho₃ ω w₁ e₁ e₂ +
    rho₃ ω w₁ e₁ e₂ ^ 2 + 2 * (e₁ ^ 2 + 2 * e₂) * gam ω w₁ e₁ e₂ -
    2 * f₅ * coefB₀ ω w₁ e₁ e₂ * coefB₁ ω w₁ e₁ e₂ - f₄ * coefB₁ ω w₁ e₁ e₂ ^ 2 -
    2 * e₁ * f₅ * coefB₁ ω w₁ e₁ e₂ ^ 2

theorem delta₁_eq (e₁ e₂ : R) :
    delta₁ ω w₁ f₅ e₁ e₂ = 2 * e₁ + 2 * X₁ ω w₁ e₁ e₂ + Y₁ ω w₁ f₅ e₁ e₂ := by
  simp only [delta₁, coefA₃, X₁, Y₁]; ring

/-- Memo (2.7). -/
theorem delta₂_eq (e₁ e₂ : R) :
    delta₂ ω w₁ f₄ f₅ e₁ e₂ = 2 * e₂ + e₁ ^ 2 - 2 * rho₂ ω w₁ e₁ e₂ + Y₂ ω w₁ f₄ f₅ e₁ e₂ := by
  simp only [delta₂, delta₁, coefA₃, coefA₂, Y₂]; ring

variable {ω w₁ f₄ f₅} [IsAdicComplete (span {(2 : R)}) R]

theorem det_isUnit {e₁ e₂ : R} (h₀ : (2 : R) ∣ ω e₁ e₂ 0) (h₂ : (2 : R) ∣ e₂) :
    IsUnit (det ω w₁ e₁ e₂) := by
  obtain ⟨p, hp⟩ := h₀
  obtain ⟨q, hq⟩ := h₂
  have e : det ω w₁ e₁ e₂ = 1 + 2 * (2 * p + 2 * p ^ 2 + 2 * e₁ * q * ω e₁ e₂ 3 * (1 + 2 * p) +
      2 * q ^ 2 * ω e₁ e₂ 3 * (w₁ + ω e₁ e₂ 1)) := by
    rw [det, hp, hq]; ring
  rw [e]
  exact isUnit_one_add_of_dvd_pow (m := 1) (by rw [pow_one]; exact Dvd.intro _ rfl)

/-- The order bookkeeping of memo §3 for one pair `e ∈ (2ⁿ)²`, `e' ∈ e + (2ʲ)²`. -/
theorem orders (h0 : ∀ e₁ e₂ : R, (2 : R) ∣ e₁ → (2 : R) ∣ e₂ → (2 : R) ∣ ω e₁ e₂ 0)
    (hlip : ∀ (j : ℕ) (e₁ e₂ e₁' e₂' : R), (2 : R) ∣ e₁ → (2 : R) ∣ e₂ → (2 : R) ∣ e₁' →
      (2 : R) ∣ e₂' → (2 : R) ^ j ∣ e₁' - e₁ → (2 : R) ^ j ∣ e₂' - e₂ →
      ∀ i, (2 : R) ^ j ∣ ω e₁' e₂' i - ω e₁ e₂ i)
    (hn : 1 ≤ n) (hjn : n ≤ j) {e₁ e₂ e₁' e₂' : R} (h₁ : (2 : R) ^ n ∣ e₁)
    (h₂ : (2 : R) ^ n ∣ e₂) (hd₁ : (2 : R) ^ j ∣ e₁' - e₁) (hd₂ : (2 : R) ^ j ∣ e₂' - e₂) :
    ChartOrd n j 1 (X₁ ω w₁ e₁ e₂) (X₁ ω w₁ e₁' e₂') ∧ ChartOrd n j 2 (Y₁ ω w₁ f₅ e₁ e₂) (Y₁ ω w₁ f₅ e₁' e₂') ∧
      ChartOrd n j 1 (rho₂ ω w₁ e₁ e₂) (rho₂ ω w₁ e₁' e₂') ∧
      ChartOrd n j 2 (Y₂ ω w₁ f₄ f₅ e₁ e₂) (Y₂ ω w₁ f₄ f₅ e₁' e₂') := by
  have h2n : (2 : R) ∣ (2 : R) ^ n := dvd_pow_self 2 (by omega)
  have h2j : (2 : R) ∣ (2 : R) ^ j := dvd_pow_self 2 (by omega)
  have ev₁ := h2n.trans h₁
  have ev₂ := h2n.trans h₂
  have ev₁' : (2 : R) ∣ e₁' := by
    rw [show e₁' = e₁ + (e₁' - e₁) by ring]; exact dvd_add ev₁ (h2j.trans hd₁)
  have ev₂' : (2 : R) ∣ e₂' := by
    rw [show e₂' = e₂ + (e₂' - e₂) by ring]; exact dvd_add ev₂ (h2j.trans hd₂)
  have E₁ : ChartOrd n j 0 e₁ e₁' := ⟨by simpa using h₁, by simpa using hd₁⟩
  have E₂ : ChartOrd n j 0 e₂ e₂' := ⟨by simpa using h₂, by simpa using hd₂⟩
  have W : ∀ i, Lip j (ω e₁ e₂ i) (ω e₁' e₂' i) := hlip j _ _ _ _ ev₁ ev₂ ev₁' ev₂' hd₁ hd₂
  have L0 : Lip j (1 + ω e₁ e₂ 0) (1 + ω e₁' e₂' 0) := (Lip.const j (1 : R)).add (W 0)
  have L1 : Lip j (w₁ + ω e₁ e₂ 1) (w₁ + ω e₁' e₂' 1) := (Lip.const j (w₁ : R)).add (W 1)
  have hD : Lip j (det ω w₁ e₁ e₂) (det ω w₁ e₁' e₂') := by
    unfold det
    exact (L0.mul (L0.add ((((Lip.const j (2 : R)).mul E₁.toLip).mul E₂.toLip).mul (W 3)))).add
      (((by rw [pow_two, pow_two]; exact E₂.toLip.mul E₂.toLip :
        Lip j (e₂ ^ 2) (e₂' ^ 2)).mul (W 3)).mul L1)
  have hDi := hD.inverse (det_isUnit (h0 _ _ ev₁ ev₂) ev₂) (det_isUnit (h0 _ _ ev₁' ev₂') ev₂')
  have B₀ : ChartOrd n j 1 (coefB₀ ω w₁ e₁ e₂) (coefB₀ ω w₁ e₁' e₂') := by
    unfold coefB₀
    exact ((E₂.sq hjn (by norm_num)).mulLip L0).mulLip hDi
  have B₁ : ChartOrd n j 1 (coefB₁ ω w₁ e₁ e₂) (coefB₁ ω w₁ e₁' e₂') := by
    unfold coefB₁
    exact (E₂.mul hjn ((((Lip.const j (2 : R)).lipMul E₁).mulLip L0).add (E₂.mulLip L1))
      (by norm_num)).neg.mulLip hDi
  have G : ChartOrd n j 1 (gam ω w₁ e₁ e₂) (gam ω w₁ e₁' e₂') := B₁.mulLip (W 3)
  have P₂ : ChartOrd n j 1 (rho₂ ω w₁ e₁ e₂) (rho₂ ω w₁ e₁' e₂') :=
    (B₀.mulLip (W 2)).add (B₁.mulLip (W 1))
  have P₃ : ChartOrd n j 1 (rho₃ ω w₁ e₁ e₂) (rho₃ ω w₁ e₁' e₂') :=
    (B₀.mulLip (W 3)).add (B₁.mulLip (W 2))
  have B₁sq := B₁.sq hjn (m := 2) (by norm_num)
  refine ⟨?_, ?_, P₂, ?_⟩
  · exact (((Lip.const j (2 : R)).lipMul E₁).mul hjn G (by norm_num)).add P₃
  · exact (Lip.const j (f₅ : R)).lipMul B₁sq
  · unfold Y₂
    refine ((((((?_ : ChartOrd n j 2 _ _).add ?_).add ?_).add ?_).sub ?_).sub ?_).sub ?_
    · exact ((Lip.const j (4 : R)).lipMul (E₁.sq hjn (m := 1) (by norm_num))).mul hjn
        (G.sq hjn (m := 2) (by norm_num)) (by norm_num)
    · exact (((Lip.const j (4 : R)).lipMul E₁).mul hjn G (m := 1) (by norm_num)).mul hjn P₃
        (by norm_num)
    · exact P₃.sq hjn (by norm_num)
    · exact ((Lip.const j (2 : R)).lipMul ((E₁.sq hjn (m := 0) (by norm_num)).add
        ((Lip.const j (2 : R)).lipMul E₂))).mul hjn G (by norm_num)
    · exact (((Lip.const j (2 : R)).mul (Lip.const j (f₅ : R))).lipMul B₀).mul hjn B₁ (by norm_num)
    · exact (Lip.const j (f₄ : R)).lipMul B₁sq
    · exact (((Lip.const j (2 : R)).lipMul E₁).mulLip (Lip.const j (f₅ : R))).mul hjn B₁sq (by norm_num)

/-- **L5.** The doubling map given by the closed formulas satisfies (H1) and (H2), as soon as
the branch coefficients are even at `s⁰` and `1`-Lipschitz on `(2R)²`. -/
theorem chartDoubling_of (h0 : ∀ e₁ e₂ : R, (2 : R) ∣ e₁ → (2 : R) ∣ e₂ → (2 : R) ∣ ω e₁ e₂ 0)
    (hlip : ∀ (j : ℕ) (e₁ e₂ e₁' e₂' : R), (2 : R) ∣ e₁ → (2 : R) ∣ e₂ → (2 : R) ∣ e₁' →
      (2 : R) ∣ e₂' → (2 : R) ^ j ∣ e₁' - e₁ → (2 : R) ^ j ∣ e₂' - e₂ →
      ∀ i, (2 : R) ^ j ∣ ω e₁' e₂' i - ω e₁ e₂ i) :
    ChartDoubling (delta₁ ω w₁ f₅) (delta₂ ω w₁ f₄ f₅) where
  congr₁ n hn e₁ e₂ h₁ h₂ := by
    obtain ⟨hX, hY, -, -⟩ := orders (f₄ := f₄) (f₅ := f₅) h0 hlip hn le_rfl h₁ h₂
      (by rw [sub_self]; exact dvd_zero _) (by rw [sub_self]; exact dvd_zero _)
    rw [delta₁_eq, show 2 * e₁ + 2 * X₁ ω w₁ e₁ e₂ + Y₁ ω w₁ f₅ e₁ e₂ - 2 * e₁ =
      2 * X₁ ω w₁ e₁ e₂ + Y₁ ω w₁ f₅ e₁ e₂ by ring]
    exact dvd_add (dvd_mul_of_pow (pow_one (2 : R)).dvd hX.1 (by expo))
      (dvd_of_pow_le hY.1 (by expo))
  congr₂ n hn e₁ e₂ h₁ h₂ := by
    obtain ⟨-, -, hX, hY⟩ := orders (f₄ := f₄) (f₅ := f₅) h0 hlip hn le_rfl h₁ h₂
      (by rw [sub_self]; exact dvd_zero _) (by rw [sub_self]; exact dvd_zero _)
    rw [delta₂_eq, show 2 * e₂ + e₁ ^ 2 - 2 * rho₂ ω w₁ e₁ e₂ + Y₂ ω w₁ f₄ f₅ e₁ e₂ -
      (2 * e₂ + e₁ ^ 2) = -(2 * rho₂ ω w₁ e₁ e₂) + Y₂ ω w₁ f₄ f₅ e₁ e₂ by ring]
    exact dvd_add (dvd_mul_of_pow (pow_one (2 : R)).dvd hX.1 (by expo)).neg_right
      (dvd_of_pow_le hY.1 (by expo))
  lip₁ n j hn hj e₁ e₂ d₁ d₂ h₁ h₂ hd₁ hd₂ := by
    obtain ⟨hX, hY, -, -⟩ := orders (f₄ := f₄) (f₅ := f₅) h0 hlip hn (by expo) h₁ h₂
      (e₁' := e₁ + d₁) (e₂' := e₂ + d₂) (by simpa using hd₁) (by simpa using hd₂)
    rw [delta₁_eq, delta₁_eq, show 2 * (e₁ + d₁) + 2 * X₁ ω w₁ (e₁ + d₁) (e₂ + d₂) +
      Y₁ ω w₁ f₅ (e₁ + d₁) (e₂ + d₂) - (2 * e₁ + 2 * X₁ ω w₁ e₁ e₂ + Y₁ ω w₁ f₅ e₁ e₂) - 2 * d₁ =
      2 * (X₁ ω w₁ (e₁ + d₁) (e₂ + d₂) - X₁ ω w₁ e₁ e₂) +
      (Y₁ ω w₁ f₅ (e₁ + d₁) (e₂ + d₂) - Y₁ ω w₁ f₅ e₁ e₂) by ring]
    exact dvd_add (dvd_mul_of_pow (pow_one (2 : R)).dvd hX.2 (by expo))
      (dvd_of_pow_le hY.2 (by expo))
  lip₂ n j hn hj e₁ e₂ d₁ d₂ h₁ h₂ hd₁ hd₂ := by
    obtain ⟨-, -, hX, hY⟩ := orders (f₄ := f₄) (f₅ := f₅) h0 hlip hn (by expo) h₁ h₂
      (e₁' := e₁ + d₁) (e₂' := e₂ + d₂) (by simpa using hd₁) (by simpa using hd₂)
    rw [delta₂_eq, delta₂_eq, show 2 * (e₂ + d₂) + (e₁ + d₁) ^ 2 - 2 * rho₂ ω w₁ (e₁ + d₁) (e₂ + d₂)
      + Y₂ ω w₁ f₄ f₅ (e₁ + d₁) (e₂ + d₂) -
      (2 * e₂ + e₁ ^ 2 - 2 * rho₂ ω w₁ e₁ e₂ + Y₂ ω w₁ f₄ f₅ e₁ e₂) - 2 * d₂ =
      (2 * e₁ * d₁ + d₁ * d₁) - 2 * (rho₂ ω w₁ (e₁ + d₁) (e₂ + d₂) - rho₂ ω w₁ e₁ e₂) +
      (Y₂ ω w₁ f₄ f₅ (e₁ + d₁) (e₂ + d₂) - Y₂ ω w₁ f₄ f₅ e₁ e₂) by ring]
    refine dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) (dvd_of_pow_le hY.2 (by expo))
    · exact dvd_mul_of_pow (dvd_mul_of_pow (pow_one (2 : R)).dvd h₁ le_rfl) hd₁ (by expo)
    · exact dvd_mul_of_pow hd₁ hd₁ (by expo)
    · exact dvd_mul_of_pow (pow_one (2 : R)).dvd hX.2 (by expo)

end Formulas

end Calculus

/-! ## The chart doubling map `Δ` and the main theorem -/

section Doubling

variable {R : Type*} [CommRing R]

/-- Exact special case `Δ(e₁, 0) = (2e₁, e₁²)` (memo §2.3), for any branch coefficients. -/
theorem delta_snd_zero (ω : R → R → ℕ → R) (w₁ f₄ f₅ e₁ : R) :
    delta₁ ω w₁ f₅ e₁ 0 = 2 * e₁ ∧ delta₂ ω w₁ f₄ f₅ e₁ 0 = e₁ ^ 2 := by
  have h0 : coefB₀ ω w₁ e₁ 0 = 0 := by simp [coefB₀]
  have h1 : coefB₁ ω w₁ e₁ 0 = 0 := by simp [coefB₁]
  have hd : delta₁ ω w₁ f₅ e₁ 0 = 2 * e₁ := by
    simp only [delta₁, coefA₃, gam, rho₃, h0, h1]; ring
  refine ⟨hd, ?_⟩
  simp only [delta₂, hd, coefA₃, coefA₂, gam, rho₃, rho₂, h0, h1]; ring

variable [IsAdicComplete (span {(2 : R)}) R] [Nontrivial R] (F : R[X])

/-- The branch coefficients `ωᵢ(e)`, `i = 0, …, 3` (zero for `i ≥ 4`). -/
noncomputable def omegaCoeff (e₁ e₂ : R) (i : ℕ) : R := (omega F e₁ e₂).coeff i

/-- The chart doubling map, first coordinate (memo Definition 2 and (2.5)). -/
noncomputable def chartDelta₁ : R → R → R := delta₁ (omegaCoeff F) (F.coeff 1) (F.coeff 5)

/-- The chart doubling map, second coordinate (memo Definition 2 and (2.6)). -/
noncomputable def chartDelta₂ : R → R → R :=
  delta₂ (omegaCoeff F) (F.coeff 1) (F.coeff 4) (F.coeff 5)

/-- **Main theorem (L1 + L2 + L5).** For every polynomial `F` with `F(0)` even over a
`2`-adically complete ring, the chart doubling map satisfies (H1) and (H2). -/
theorem chartDoubling (hF : (2 : R) ∣ F.coeff 0) :
    ChartDoubling (chartDelta₁ F) (chartDelta₂ F) :=
  chartDoubling_of (fun _ _ h₁ h₂ ↦ (omega_isBranch hF h₁ h₂).2.1)
    (fun _ _ _ _ _ h₁ h₂ h₁' h₂' hd₁ hd₂ i ↦ omega_lipschitz hF h₁ h₂ h₁' h₂' hd₁ hd₂ i)

/-- `Δ` maps `(2R)²` into `(2R)²` ((H1) at `n = 1`). -/
theorem chartDelta_two_dvd (hF : (2 : R) ∣ F.coeff 0) {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁)
    (h₂ : (2 : R) ∣ e₂) : (2 : R) ∣ chartDelta₁ F e₁ e₂ ∧ (2 : R) ∣ chartDelta₂ F e₁ e₂ := by
  have H := chartDoubling F hF
  have k₁ := H.congr₁ 1 le_rfl e₁ e₂ (by simpa using h₁) (by simpa using h₂)
  have k₂ := H.congr₂ 1 le_rfl e₁ e₂ (by simpa using h₁) (by simpa using h₂)
  have t : (2 : R) ∣ (2 : R) ^ (2 * 1 + 1) := dvd_pow_self 2 (by norm_num)
  constructor
  · rw [show chartDelta₁ F e₁ e₂ = (chartDelta₁ F e₁ e₂ - 2 * e₁) + 2 * e₁ by ring]
    exact dvd_add (t.trans k₁) (dvd_mul_right _ _)
  · rw [show chartDelta₂ F e₁ e₂ = (chartDelta₂ F e₁ e₂ - (2 * e₂ + e₁ ^ 2)) + (2 * e₂ + e₁ ^ 2)
      by ring]
    exact dvd_add (t.trans k₂) (dvd_add (dvd_mul_right _ _) (dvd_pow h₁ (by norm_num)))

/-- The Halving Lemma in coordinates for the actual chart doubling (`halve_coord` of B67). -/
theorem chart_halve_coord (hF : (2 : R) ∣ F.coeff 0) (c : R) (n : ℕ) (e : R × R)
    (he : e ∈ SCoord c (n + 2)) :
    ∃ x ∈ SCoord c (n + 1), chartDelta₁ F x.1 x.2 = e.1 ∧ chartDelta₂ F x.1 x.2 = e.2 :=
  halve_coord (chartDoubling F hF) c n e he

end Doubling

/-! ## Memo Lemmas 3 and 4(a): the interpolating function and the norm identity

These tie the formula-defined `Δ` to codex's bridge (`chart-bridge.md`): with
`g = a + bW`, `a = s⁴ + a₃s³ + a₂s² + (b₁ + b₀w₁)s + b₀`, `b = b₀ + b₁s`, one has
`a + bω_e = β u_e²` (`interp`), `a − b(1 + w₁s) ∈ s²R[s]` (`interp_conj`), and the norm
`N = a² − ab − b²F` equals `s² u_e² (s² − Δ₁s + Δ₂)` (`norm_identity`). -/

section Norm

variable {R : Type*} [CommRing R]

/-- The quartic part `a` of `g = a + bW`. -/
noncomputable def polyA (a₂ a₃ b₀ b₁ w₁ : R) : R[X] :=
  X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C (b₁ + b₀ * w₁) * X + C b₀

/-- The linear part `b` of `g = a + bW`. -/
noncomputable def polyB (b₀ b₁ : R) : R[X] := C b₀ + C b₁ * X

/-- A polynomial of degree `≤ 5` vanishing at `0`, from its coefficients. -/
noncomputable def quinticF (f₁ f₂ f₃ f₄ f₅ : R) : R[X] :=
  C f₁ * X + C f₂ * X ^ 2 + C f₃ * X ^ 3 + C f₄ * X ^ 4 + C f₅ * X ^ 5

theorem quinticF_coeff (f₁ f₂ f₃ f₄ f₅ : R) :
    (quinticF f₁ f₂ f₃ f₄ f₅).coeff 0 = 0 ∧ (quinticF f₁ f₂ f₃ f₄ f₅).coeff 1 = f₁ ∧
      (quinticF f₁ f₂ f₃ f₄ f₅).coeff 2 = f₂ ∧ (quinticF f₁ f₂ f₃ f₄ f₅).coeff 3 = f₃ ∧
      (quinticF f₁ f₂ f₃ f₄ f₅).coeff 4 = f₄ ∧ (quinticF f₁ f₂ f₃ f₄ f₅).coeff 5 = f₅ := by
  simp [quinticF, coeff_X, coeff_X_pow]

/-- The polynomial identity behind Lemma 4(a): with `Δ₁, Δ₂` given by (2.5), (2.6) in terms of
free `a₂, a₃, b₀, b₁`, the difference `N − s²u²(s² − Δ₁s + Δ₂)` is `s²` times a cubic. -/
theorem norm_poly (a₂ a₃ b₀ b₁ e₁ e₂ f₁ f₂ f₃ f₄ f₅ : R) :
    ∃ r : R[X], r.natDegree ≤ 3 ∧
      polyA a₂ a₃ b₀ b₁ f₁ ^ 2 - polyA a₂ a₃ b₀ b₁ f₁ * polyB b₀ b₁ -
        polyB b₀ b₁ ^ 2 * quinticF f₁ f₂ f₃ f₄ f₅ -
        X ^ 2 * quartic e₁ e₂ * chartU (-2 * a₃ - 2 * e₁ + f₅ * b₁ ^ 2)
          (a₃ ^ 2 + 2 * a₂ - 2 * f₅ * b₀ * b₁ - f₄ * b₁ ^ 2 -
            2 * e₁ * (-2 * a₃ - 2 * e₁ + f₅ * b₁ ^ 2) - e₁ ^ 2 - 2 * e₂) = X ^ 2 * r := by
  refine ⟨C (a₂*b₀ - 2*a₂*e₂^2 - a₃^2*e₂^2 - 4*a₃*e₁*e₂^2 - b₀^2*f₂ + b₀^2*f₁^2
      + 2*b₀*b₁*e₂^2*f₅ - b₀*b₁*f₁ + 2*b₁^2*e₁*e₂^2*f₅ + b₁^2*e₂^2*f₄ - 3*e₁^2*e₂^2 + 2*e₂^3)
    + C (2*a₂*b₀*f₁ + a₂*b₁ + 4*a₂*e₁*e₂ + 2*a₃^2*e₁*e₂ + a₃*b₀ + 8*a₃*e₁^2*e₂ - 2*a₃*e₂^2
      - b₀^2*f₃ - 4*b₀*b₁*e₁*e₂*f₅ - 2*b₀*b₁*f₂ - 4*b₁^2*e₁^2*e₂*f₅ - 2*b₁^2*e₁*e₂*f₄
      + b₁^2*e₂^2*f₅ - b₁^2*f₁ + 6*e₁^3*e₂ - 6*e₁*e₂^2) * X
    + C (a₂^2 - 2*a₂*e₁^2 - 4*a₂*e₂ - a₃^2*e₁^2 - 2*a₃^2*e₂ + 2*a₃*b₀*f₁ + a₃*b₁ - 4*a₃*e₁^3
      - 4*a₃*e₁*e₂ - b₀^2*f₄ + 2*b₀*b₁*e₁^2*f₅ + 4*b₀*b₁*e₂*f₅ - 2*b₀*b₁*f₃ + b₀
      + 2*b₁^2*e₁^3*f₅ + b₁^2*e₁^2*f₄ + 2*b₁^2*e₁*e₂*f₅ + 2*b₁^2*e₂*f₄ - b₁^2*f₂ - 3*e₁^4
      + 3*e₂^2) * X ^ 2
    + C (2*a₂*a₃ + 4*a₂*e₁ + 2*a₃^2*e₁ + 6*a₃*e₁^2 - 4*a₃*e₂ - b₀^2*f₅ - 4*b₀*b₁*e₁*f₅
      - 2*b₀*b₁*f₄ + 2*b₀*f₁ - 3*b₁^2*e₁^2*f₅ - 2*b₁^2*e₁*f₄ + 2*b₁^2*e₂*f₅ - b₁^2*f₃ + b₁
      + 4*e₁^3 - 6*e₁*e₂) * X ^ 3, by compute_degree, ?_⟩
  simp only [polyA, polyB, quinticF, quartic, chartU, map_add, map_sub, map_mul, map_neg,
    map_pow, map_ofNat]
  ring

/-- Cramer's rule for the linear system (2.1), (2.2). -/
theorem cramer {ω : R → R → ℕ → R} {w₁ e₁ e₂ : R} (hu : IsUnit (det ω w₁ e₁ e₂)) :
    coefB₀ ω w₁ e₁ e₂ * (1 + ω e₁ e₂ 0) = e₂ ^ 2 * (1 + gam ω w₁ e₁ e₂) ∧
      coefB₀ ω w₁ e₁ e₂ * (w₁ + ω e₁ e₂ 1) + coefB₁ ω w₁ e₁ e₂ * (1 + ω e₁ e₂ 0) =
        -2 * e₁ * e₂ * (1 + gam ω w₁ e₁ e₂) := by
  have hb0 : coefB₀ ω w₁ e₁ e₂ * det ω w₁ e₁ e₂ = e₂ ^ 2 * (1 + ω e₁ e₂ 0) := by
    rw [coefB₀, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hb1 : coefB₁ ω w₁ e₁ e₂ * det ω w₁ e₁ e₂ =
      -(e₂ * (2 * e₁ * (1 + ω e₁ e₂ 0) + e₂ * (w₁ + ω e₁ e₂ 1))) := by
    rw [coefB₁, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  constructor
  · apply sub_eq_zero.mp
    refine hu.mul_left_eq_zero.mp ?_
    simp only [det, gam] at hb0 hb1 ⊢
    linear_combination (1 + ω e₁ e₂ 0) * hb0 - e₂ ^ 2 * ω e₁ e₂ 3 * hb1
  · apply sub_eq_zero.mp
    refine hu.mul_left_eq_zero.mp ?_
    simp only [det, gam] at hb0 hb1 ⊢
    linear_combination (w₁ + ω e₁ e₂ 1) * hb0 + (1 + ω e₁ e₂ 0 + 2 * e₁ * e₂ * ω e₁ e₂ 3) * hb1

variable [IsAdicComplete (span {(2 : R)}) R] [Nontrivial R] (F : R[X])

/-- `a` for the chart point `e`. -/
noncomputable def chartA (e₁ e₂ : R) : R[X] :=
  polyA (coefA₂ (omegaCoeff F) (F.coeff 1) e₁ e₂) (coefA₃ (omegaCoeff F) (F.coeff 1) e₁ e₂)
    (coefB₀ (omegaCoeff F) (F.coeff 1) e₁ e₂) (coefB₁ (omegaCoeff F) (F.coeff 1) e₁ e₂) (F.coeff 1)

/-- `b` for the chart point `e`. -/
noncomputable def chartB (e₁ e₂ : R) : R[X] :=
  polyB (coefB₀ (omegaCoeff F) (F.coeff 1) e₁ e₂) (coefB₁ (omegaCoeff F) (F.coeff 1) e₁ e₂)

/-- The norm `N = a² − ab − b²F` of `g = a + bW` from `K(s, W)` to `K(s)`. -/
noncomputable def chartN (e₁ e₂ : R) : R[X] :=
  chartA F e₁ e₂ ^ 2 - chartA F e₁ e₂ * chartB F e₁ e₂ - chartB F e₁ e₂ ^ 2 * F

variable {F}

theorem omega_eq (hF : (2 : R) ∣ F.coeff 0) {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁) (h₂ : (2 : R) ∣ e₂) :
    omega F e₁ e₂ = C (omegaCoeff F e₁ e₂ 0) + C (omegaCoeff F e₁ e₂ 1) * X +
      C (omegaCoeff F e₁ e₂ 2) * X ^ 2 + C (omegaCoeff F e₁ e₂ 3) * X ^ 3 := by
  have hd := (omega_isBranch hF h₁ h₂).1
  rw [quartic_degree] at hd
  have hn : (omega F e₁ e₂).natDegree < 4 := by
    by_cases h0 : omega F e₁ e₂ = 0
    · rw [h0]; simp
    · exact (natDegree_lt_iff_degree_lt h0).mpr hd
  conv_lhs => rw [as_sum_range' _ 4 hn]
  simp [Finset.sum_range_succ, omegaCoeff, ← C_mul_X_pow_eq_monomial]

/-- **Lemma 3.** `a + bω_e = β u_e²` with `β = 1 + b₁ω₃`: `g` vanishes to order two on the
first sheet over `u_e`. -/
theorem interp (hF : (2 : R) ∣ F.coeff 0) {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁) (h₂ : (2 : R) ∣ e₂) :
    chartA F e₁ e₂ + chartB F e₁ e₂ * omega F e₁ e₂ =
      C (1 + gam (omegaCoeff F) (F.coeff 1) e₁ e₂) * quartic e₁ e₂ := by
  obtain ⟨k1, k2⟩ := cramer (ω := omegaCoeff F) (w₁ := F.coeff 1)
    (det_isUnit (ω := omegaCoeff F) (omega_isBranch hF h₁ h₂).2.1 h₂)
  have c1 := congrArg C k1
  have c2 := congrArg C k2
  rw [omega_eq hF h₁ h₂]
  simp only [chartA, chartB, polyA, polyB, coefA₃, coefA₂, rho₂, rho₃, gam, quartic, chartU,
    map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one] at c1 c2 ⊢
  linear_combination c1 + X * c2

omit [IsAdicComplete (span {(2 : R)}) R] [Nontrivial R] in
/-- `a − b(1 + w₁s)` is divisible by `s²`: `g` vanishes to order two at `ιP₀ = (0, −1)`. -/
theorem interp_conj (F : R[X]) (e₁ e₂ : R) :
    chartA F e₁ e₂ - chartB F e₁ e₂ * (1 + C (F.coeff 1) * X) =
      X ^ 2 * (X ^ 2 + C (coefA₃ (omegaCoeff F) (F.coeff 1) e₁ e₂) * X +
        C (coefA₂ (omegaCoeff F) (F.coeff 1) e₁ e₂) -
        C (coefB₁ (omegaCoeff F) (F.coeff 1) e₁ e₂ * F.coeff 1)) := by
  simp only [chartA, chartB, polyA, polyB, map_add, map_mul]
  ring

omit [IsAdicComplete (span {(2 : R)}) R] [Nontrivial R] in
theorem quartic_natDegree [Nontrivial R] (e₁ e₂ : R) : (quartic e₁ e₂).natDegree = 4 := by
  unfold quartic chartU; compute_degree!

omit [IsAdicComplete (span {(2 : R)}) R] in
/-- The branch modulo `s²` is `w₁s`. -/
theorem isBranch_X_sq
    (hF : F = quinticF (F.coeff 1) (F.coeff 2) (F.coeff 3) (F.coeff 4) (F.coeff 5)) :
    IsBranch (X ^ 2) F (C (F.coeff 1) * X) := by
  refine ⟨(degree_C_mul_X_le _).trans_lt ?_, by simp, ⟨C (F.coeff 1) ^ 2 - C (F.coeff 2) -
      C (F.coeff 3) * X - C (F.coeff 4) * X ^ 2 - C (F.coeff 5) * X ^ 3, ?_⟩⟩
  · rw [degree_X_pow]; exact_mod_cast (by norm_num : (1 : ℕ) < 2)
  simp only [quinticF] at hF
  linear_combination (-1 : R[X]) * hF

/-- **Lemma 4(a), the norm identity.** For `F` of degree `≤ 5` with `F(0) = 0` and
`e ∈ (2R)²`: `N = s² u_e² (s² − Δ₁(e)s + Δ₂(e))`, with no coprimality assumption (it covers
`e₂ = 0` and repeated roots). -/
theorem norm_identity
    (hF : F = quinticF (F.coeff 1) (F.coeff 2) (F.coeff 3) (F.coeff 4) (F.coeff 5))
    {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁) (h₂ : (2 : R) ∣ e₂) :
    chartN F e₁ e₂ =
      X ^ 2 * quartic e₁ e₂ * chartU (chartDelta₁ F e₁ e₂) (chartDelta₂ F e₁ e₂) := by
  have hF0 : F.coeff 0 = 0 := by rw [hF]; exact (quinticF_coeff _ _ _ _ _).1
  have hF2 : (2 : R) ∣ F.coeff 0 := by rw [hF0]; exact dvd_zero _
  set A := chartA F e₁ e₂ with hA
  set B := chartB F e₁ e₂ with hB
  set q := quartic e₁ e₂ with hq
  have hM6 : (X ^ 2 * q).Monic := (monic_X_pow 2).mul (quartic_monic e₁ e₂)
  have hM62 : C 2 ∣ X ^ 2 * q - X ^ 6 := by
    obtain ⟨p, hp⟩ := two_dvd_quartic_sub h₁ h₂
    exact ⟨X ^ 2 * p, by linear_combination X ^ 2 * hp⟩
  -- the branch modulo `s² u_e²` and its two reductions
  obtain ⟨Ω, hΩ⟩ := exists_isBranch hM6 hM62 (by norm_num) hF2
  have hu : Ω %ₘ q = omega F e₁ e₂ :=
    omega_unique hF2 h₁ h₂ (hΩ.of_dvd (quartic_monic _ _) (two_dvd_quartic_sub h₁ h₂)
      (by norm_num) (dvd_mul_left _ _))
  have hX2 := isBranch_X_sq hF
  have hx : Ω %ₘ X ^ 2 = C (F.coeff 1) * X :=
    (hΩ.of_dvd (monic_X_pow 2) (m' := 2) (by simp) (by norm_num) (dvd_mul_right _ _)).unique
      (monic_X_pow 2) (m := 2) (by simp) hX2
  have e1 := modByMonic_add_div Ω q
  have e2 := modByMonic_add_div Ω (X ^ 2)
  rw [hu] at e1
  rw [hx] at e2
  obtain ⟨r, hr⟩ := hΩ.2.2
  have i1 := interp hF2 h₁ h₂
  have i2 := interp_conj F e₁ e₂
  rw [← hA, ← hB, ← hq] at i1
  rw [← hA, ← hB] at i2
  -- `s² u_e²` divides `N`
  have hdvd : X ^ 2 * q ∣ chartN F e₁ e₂ := by
    refine ⟨(C (1 + gam (omegaCoeff F) (F.coeff 1) e₁ e₂) + B * (Ω /ₘ q)) *
      ((X ^ 2 + C (coefA₃ (omegaCoeff F) (F.coeff 1) e₁ e₂) * X +
        C (coefA₂ (omegaCoeff F) (F.coeff 1) e₁ e₂) -
        C (coefB₁ (omegaCoeff F) (F.coeff 1) e₁ e₂ * F.coeff 1)) - B * (Ω /ₘ X ^ 2)) +
      B ^ 2 * r, ?_⟩
    simp only [chartN, ← hA, ← hB]
    linear_combination (A - B - B * Ω) * (i1 - B * e1) +
      (q * (C (1 + gam (omegaCoeff F) (F.coeff 1) e₁ e₂) + B * (Ω /ₘ q))) * (i2 + B * e2) +
      B ^ 2 * hr
  -- the difference with the claimed factorization has degree `< 6`
  obtain ⟨t, ht, hR⟩ := norm_poly (coefA₂ (omegaCoeff F) (F.coeff 1) e₁ e₂)
    (coefA₃ (omegaCoeff F) (F.coeff 1) e₁ e₂) (coefB₀ (omegaCoeff F) (F.coeff 1) e₁ e₂)
    (coefB₁ (omegaCoeff F) (F.coeff 1) e₁ e₂) e₁ e₂ (F.coeff 1) (F.coeff 2) (F.coeff 3)
    (F.coeff 4) (F.coeff 5)
  have hN : chartN F e₁ e₂ - X ^ 2 * q * chartU (chartDelta₁ F e₁ e₂) (chartDelta₂ F e₁ e₂) =
      X ^ 2 * t := by
    rw [← hR]
    simp only [chartN, ← hA, ← hB]
    change _ = A ^ 2 - A * B - B ^ 2 * quinticF (F.coeff 1) (F.coeff 2) (F.coeff 3) (F.coeff 4)
      (F.coeff 5) - X ^ 2 * q * chartU (chartDelta₁ F e₁ e₂) (chartDelta₂ F e₁ e₂)
    linear_combination (-B ^ 2) * hF
  have hdvd' : X ^ 2 * q ∣ X ^ 2 * t := by
    rw [← hN]; exact dvd_sub hdvd (dvd_mul_right _ _)
  have h0 : X ^ 2 * t = 0 := by
    by_contra hne
    refine hM6.not_dvd_of_natDegree_lt hne ?_ hdvd'
    rw [(monic_X_pow 2).natDegree_mul (quartic_monic e₁ e₂),
      natDegree_X_pow, quartic_natDegree]
    calc (X ^ 2 * t).natDegree ≤ (X ^ 2 : R[X]).natDegree + t.natDegree := natDegree_mul_le
      _ ≤ 2 + 3 := by rw [natDegree_X_pow]; omega
      _ < 2 + 4 := by norm_num
  rw [h0] at hN
  exact sub_eq_zero.mp hN

omit [IsAdicComplete (span {(2 : R)}) R] [Nontrivial R] in
theorem two_dvd_chartU_sub {d₁ d₂ : R} (h₁ : (2 : R) ∣ d₁) (h₂ : (2 : R) ∣ d₂) :
    C 2 ∣ chartU d₁ d₂ - X ^ 2 := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨-C a * X + C b, by simp only [chartU, map_mul, map_ofNat]; ring⟩

/-- **Interpolation data for the class transport.** Over `R` (before passing to the fraction
field), these are the hypotheses `hW`, `hsep`, `hn`, `hfirst`, `hU`, `hP`, `hV` of codex's
`ElevenChartClassTransport.chartClass_sq_of_interpolation`, with `g = a + bW`, `W` the branch
modulo the norm `N`, `d = Δ(e)`, and graph ordinates `rU = ω_e`, `rV = ω_{Δ(e)}`. -/
theorem interpolation_data
    (hF : F = quinticF (F.coeff 1) (F.coeff 2) (F.coeff 3) (F.coeff 4) (F.coeff 5))
    {e₁ e₂ : R} (h₁ : (2 : R) ∣ e₁) (h₂ : (2 : R) ∣ e₂) :
    ∃ W : R[X], chartN F e₁ e₂ ∣ W ^ 2 + W - F ∧
      IsUnit (2 * AdjoinRoot.mk (chartN F e₁ e₂) W + 1) ∧
      chartN F e₁ e₂ =
        chartU e₁ e₂ ^ 2 * X ^ 2 * chartU (chartDelta₁ F e₁ e₂) (chartDelta₂ F e₁ e₂) ∧
      (∃ h : AdjoinRoot (chartN F e₁ e₂), IsUnit h ∧
        AdjoinRoot.mk _ (chartA F e₁ e₂) + AdjoinRoot.mk _ (chartB F e₁ e₂) * AdjoinRoot.mk _ W =
          AdjoinRoot.mk _ (chartU e₁ e₂) ^ 2 * h) ∧
      chartU e₁ e₂ ∣ W - omega F e₁ e₂ ∧ X ∣ W ∧
      chartU (chartDelta₁ F e₁ e₂) (chartDelta₂ F e₁ e₂) ∣
        W - omega F (chartDelta₁ F e₁ e₂) (chartDelta₂ F e₁ e₂) := by
  have hF0 : F.coeff 0 = 0 := by rw [hF]; exact (quinticF_coeff _ _ _ _ _).1
  have hF2 : (2 : R) ∣ F.coeff 0 := by rw [hF0]; exact dvd_zero _
  obtain ⟨hd₁, hd₂⟩ := chartDelta_two_dvd F hF2 h₁ h₂
  have hN := norm_identity hF h₁ h₂
  set d₁ := chartDelta₁ F e₁ e₂ with hd₁def
  set d₂ := chartDelta₂ F e₁ e₂ with hd₂def
  set N := chartN F e₁ e₂ with hNdef
  set A := chartA F e₁ e₂ with hA
  set B := chartB F e₁ e₂ with hB
  set U := chartU e₁ e₂ with hU
  set V := chartU d₁ d₂ with hV
  have hq : quartic e₁ e₂ = U ^ 2 := rfl
  have hNm : N.Monic := by
    rw [hN]; exact ((monic_X_pow 2).mul (quartic_monic _ _)).mul (chartU_monic _ _)
  have hN2 : C 2 ∣ N - X ^ 8 := by
    rw [hN]
    obtain ⟨p, hp⟩ := two_dvd_quartic_sub h₁ h₂
    obtain ⟨p', hp'⟩ := two_dvd_chartU_sub hd₁ hd₂
    exact ⟨X ^ 2 * (p * V + X ^ 4 * p'), by linear_combination X ^ 2 * V * hp + X ^ 6 * hp'⟩
  obtain ⟨W, hW⟩ := exists_isBranch hNm hN2 (by norm_num) hF2
  have hdq : quartic e₁ e₂ ∣ N := ⟨X ^ 2 * V, by rw [hN]; ring⟩
  have hdX : X ^ 2 ∣ N := ⟨quartic e₁ e₂ * V, by rw [hN]; ring⟩
  have hdV : V ∣ N := ⟨X ^ 2 * quartic e₁ e₂, by rw [hN]; ring⟩
  have hu : W %ₘ quartic e₁ e₂ = omega F e₁ e₂ :=
    omega_unique hF2 h₁ h₂
      (hW.of_dvd (quartic_monic _ _) (two_dvd_quartic_sub h₁ h₂) (by norm_num) hdq)
  have hx : W %ₘ X ^ 2 = C (F.coeff 1) * X :=
    (hW.of_dvd (monic_X_pow 2) (m' := 2) (by simp) (by norm_num) hdX).unique
      (monic_X_pow 2) (m := 2) (by simp) (isBranch_X_sq hF)
  have hv : W %ₘ V = omega F d₁ d₂ %ₘ V :=
    (hW.of_dvd (chartU_monic _ _) (two_dvd_chartU_sub hd₁ hd₂) (by norm_num) hdV).unique
      (chartU_monic _ _) (two_dvd_chartU_sub hd₁ hd₂)
      ((omega_isBranch hF2 hd₁ hd₂).of_dvd (chartU_monic _ _) (two_dvd_chartU_sub hd₁ hd₂)
        (by norm_num) (dvd_pow_self _ two_ne_zero))
  have e1 := modByMonic_add_div W (quartic e₁ e₂)
  have e2 := modByMonic_add_div W (X ^ 2)
  have f1 := modByMonic_add_div W V
  have f2 := modByMonic_add_div (omega F d₁ d₂) V
  rw [hu, hq] at e1
  rw [hx] at e2
  have i1 := interp hF2 h₁ h₂
  rw [← hA, ← hB, hq] at i1
  have := isAdicComplete_adjoinRoot hNm
  refine ⟨W, hW.2.2, isUnit_two_mul_add_one _ (root_pow_dvd hN2) (mk_mem_of_coeff hW.2.1),
    hN.trans (by rw [hq]; ring), ?_, ⟨U * (W /ₘ U ^ 2), by linear_combination -e1⟩,
    ⟨C (F.coeff 1) + X * (W /ₘ X ^ 2), by linear_combination -e2⟩,
    ⟨W /ₘ V - omega F d₁ d₂ /ₘ V, by linear_combination -f1 + f2 + hv⟩⟩
  -- the first-sheet factorization `a + bW = u_e² · (unit)`
  have hb0 : coefB₀ (omegaCoeff F) (F.coeff 1) e₁ e₂ = e₂ * (e₂ * (1 + omegaCoeff F e₁ e₂ 0) *
      Ring.inverse (det (omegaCoeff F) (F.coeff 1) e₁ e₂)) := by unfold coefB₀; ring
  have hb1 : coefB₁ (omegaCoeff F) (F.coeff 1) e₁ e₂ = e₂ * (-(2 * e₁ * (1 + omegaCoeff F e₁ e₂ 0)
      + e₂ * (F.coeff 1 + omegaCoeff F e₁ e₂ 1)) *
      Ring.inverse (det (omegaCoeff F) (F.coeff 1) e₁ e₂)) := by unfold coefB₁; ring
  obtain ⟨c₀, hc₀⟩ : (2 : R) ∣ coefB₀ (omegaCoeff F) (F.coeff 1) e₁ e₂ := by
    rw [hb0]; exact h₂.mul_right _
  obtain ⟨c₁, hc₁⟩ : (2 : R) ∣ coefB₁ (omegaCoeff F) (F.coeff 1) e₁ e₂ := by
    rw [hb1]; exact h₂.mul_right _
  refine ⟨AdjoinRoot.mk N (C (1 + gam (omegaCoeff F) (F.coeff 1) e₁ e₂) + B * (W /ₘ U ^ 2)),
    ?_, ?_⟩
  · have e : C (1 + gam (omegaCoeff F) (F.coeff 1) e₁ e₂) + B * (W /ₘ U ^ 2) =
        1 + C 2 * (C (c₁ * omegaCoeff F e₁ e₂ 3) + (C c₀ + C c₁ * X) * (W /ₘ U ^ 2)) := by
      simp only [hB, gam, chartB, polyB, hc₀, hc₁, map_add, map_mul, map_one]; ring
    rw [e, map_add, map_one, map_mul, AdjoinRoot.mk_C, map_ofNat]
    exact isUnit_one_add_of_dvd_pow (m := 1) (by rw [pow_one]; exact Dvd.intro _ rfl)
  · rw [← map_mul, ← map_add, ← map_pow, ← map_mul]
    congr 1
    linear_combination i1 - B * e1

end Norm

/-! ## B36's dyadic ring and `F = π⁻¹((1+s)⁵ − 1)` -/

section Eleven

open ElevenDyadicCompletion

local notation "O" => ElevenDyadicCompletion.Ring

/-- `π = 2 − t = 5c`, as an element of `O`. -/
noncomputable def piO : O := 5 * coefficient

theorem piO_eq : piO = algebraMap (NumberField.RingOfIntegers ElevenRealField) O
    (2 - elevenRealTrace) := five_mul_coefficient

theorem piO_isUnit : IsUnit piO := by
  have h5 : IsUnit (5 : O) := by simpa using odd_nat_isUnit 5 (by decide)
  exact h5.mul ((isUnit_iff_residue_ne_zero _).mpr
    (by rw [reduction_coefficient]; exact ElevenGoodReduction.residuePi_ne_zero))

/-- `π⁻¹`. -/
noncomputable def piInv : O := Ring.inverse piO

/-- The curve polynomial `F(s) = ((1+s)⁵ − 1)/π` of `W² + W = F(s)`. -/
noncomputable def elevenF : O[X] :=
  quinticF (5 * piInv) (10 * piInv) (10 * piInv) (5 * piInv) piInv

theorem pi_mul_elevenF : C piO * elevenF = (1 + X) ^ 5 - 1 := by
  have h := Ring.mul_inverse_cancel piO piO_isUnit
  have hC := congrArg C h
  simp only [map_mul, map_one] at hC
  simp only [elevenF, quinticF, piInv, map_mul, map_ofNat]
  linear_combination (5 * X + 10 * X ^ 2 + 10 * X ^ 3 + 5 * X ^ 4 + X ^ 5) * hC

theorem elevenF_eq : elevenF = quinticF (elevenF.coeff 1) (elevenF.coeff 2) (elevenF.coeff 3)
    (elevenF.coeff 4) (elevenF.coeff 5) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ :=
    quinticF_coeff (5 * piInv) (10 * piInv) (10 * piInv) (5 * piInv) piInv
  simp only [elevenF] at *
  rw [h1, h2, h3, h4, h5]

theorem two_dvd_elevenF_coeff_zero : (2 : O) ∣ elevenF.coeff 0 := by
  rw [elevenF, (quinticF_coeff _ _ _ _ _).1]; exact dvd_zero _

/-- **(H1) and (H2) for the actual chart doubling of `W² + W = ((1+s)⁵ − 1)/π` over `O`.** -/
theorem eleven_chartDoubling : ChartDoubling (chartDelta₁ elevenF) (chartDelta₂ elevenF) :=
  chartDoubling elevenF two_dvd_elevenF_coeff_zero

/-- The norm identity `N = s² u_e² u_{Δ(e)}` for the actual chart, `e ∈ (2O)²`. -/
theorem eleven_norm_identity {e₁ e₂ : O} (h₁ : (2 : O) ∣ e₁) (h₂ : (2 : O) ∣ e₂) :
    chartN elevenF e₁ e₂ =
      X ^ 2 * quartic e₁ e₂ * chartU (chartDelta₁ elevenF e₁ e₂) (chartDelta₂ elevenF e₁ e₂) :=
  norm_identity elevenF_eq h₁ h₂

/-- The interpolation data for codex's class transport, for the actual chart over `O`. -/
theorem eleven_interpolation_data {e₁ e₂ : O} (h₁ : (2 : O) ∣ e₁) (h₂ : (2 : O) ∣ e₂) :
    ∃ W : O[X], chartN elevenF e₁ e₂ ∣ W ^ 2 + W - elevenF ∧
      IsUnit (2 * AdjoinRoot.mk (chartN elevenF e₁ e₂) W + 1) ∧
      chartN elevenF e₁ e₂ = chartU e₁ e₂ ^ 2 * X ^ 2 *
        chartU (chartDelta₁ elevenF e₁ e₂) (chartDelta₂ elevenF e₁ e₂) ∧
      (∃ h : AdjoinRoot (chartN elevenF e₁ e₂), IsUnit h ∧
        AdjoinRoot.mk _ (chartA elevenF e₁ e₂) +
          AdjoinRoot.mk _ (chartB elevenF e₁ e₂) * AdjoinRoot.mk _ W =
          AdjoinRoot.mk _ (chartU e₁ e₂) ^ 2 * h) ∧
      chartU e₁ e₂ ∣ W - omega elevenF e₁ e₂ ∧ X ∣ W ∧
      chartU (chartDelta₁ elevenF e₁ e₂) (chartDelta₂ elevenF e₁ e₂) ∣
        W - omega elevenF (chartDelta₁ elevenF e₁ e₂) (chartDelta₂ elevenF e₁ e₂) :=
  interpolation_data elevenF_eq h₁ h₂

/-- The Halving Lemma in coordinates for the actual chart over `O`. -/
theorem eleven_halve_coord (c : O) (n : ℕ) (e : O × O) (he : e ∈ SCoord c (n + 2)) :
    ∃ x ∈ SCoord c (n + 1),
      chartDelta₁ elevenF x.1 x.2 = e.1 ∧ chartDelta₂ elevenF x.1 x.2 = e.2 :=
  halve_coord eleven_chartDoubling c n e he

end Eleven

end Proofs.Beal.ElevenChartDoubling
