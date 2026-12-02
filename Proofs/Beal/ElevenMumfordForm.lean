module

public import Proofs.Beal.ElevenAffineRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-! # Mumford form of ideals of the monic quintic coordinate ring

Let `A = k[X][y]/(y² − f)` with `f = X⁵ − c`. The ring `A` is free over the
principal ideal domain `k[X]` with basis `1, y`, so every nonzero ideal has a
Hermite normal form. Concretely, every nonzero ideal is

  `I = (h) · (u, y − v)`

with `h ≠ 0`, `u` monic, `deg v < deg u` and `u ∣ v² − f` (Mumford form).

Proof outline.
* `imIdeal I` is the ideal of second coordinates of elements of `I`. It is `(h)`
  with `h ≠ 0` because `I ≠ ⊥` and `I` is stable under multiplication by `y`.
* Pick `z₀ ∈ I` with second coordinate `h`. Then `y z₀ ∈ I` shows `h` divides the
  first coordinate of `z₀`, so `z₀ = h (y − v₀)`.
* `quotIdeal I h = {p | h p ∈ I}` contains `f − v₀²`, which is nonzero for parity
  of degree, so it is `(u)` with `u` monic.
* Every element of `I` reduces modulo `z₀` to an element of `I ∩ k[X] ⊆ (h)`.
  Finally replace `v₀` by its remainder modulo `u`.
-/

@[expose] public section

namespace Proofs.Beal.ElevenMumfordForm

open Polynomial Ideal
open Proofs.Beal.ElevenAffineRing

variable {k : Type*} [Field k] {c : k}

/-! ## Coordinates -/

section coordinates

/-- Every element is `re + im · y`. -/
theorem eq_re_add_im_mul (z : CoordinateRing c) :
    z = algebraMap k[X] _ z.re + algebraMap k[X] _ z.im * ordinate c := by
  apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]

@[simp] theorem re_algebraMap_mul (p : k[X]) (z : CoordinateRing c) :
    (algebraMap k[X] _ p * z).re = p * z.re := by
  simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]

@[simp] theorem im_algebraMap_mul (p : k[X]) (z : CoordinateRing c) :
    (algebraMap k[X] _ p * z).im = p * z.im := by
  simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]

/-- Multiplication by `y` sends `a + b y` to `b f + a y`; its second coordinate is `a`. -/
@[simp] theorem im_ordinate_mul (z : CoordinateRing c) : (ordinate c * z).im = z.re := by
  simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]

@[simp] theorem re_ordinate_mul (z : CoordinateRing c) :
    (ordinate c * z).re = branchPolynomial c * z.im := by
  simp [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]

/-- The branch polynomial is not a square: its degree `5` is odd. -/
theorem sub_sq_ne_zero (v : k[X]) : branchPolynomial c - v ^ 2 ≠ 0 := by
  intro h
  have hd := congrArg natDegree (sub_eq_zero.mp h)
  rw [natDegree_pow, branchPolynomial, natDegree_X_pow_sub_C] at hd
  omega

end coordinates

/-! ## Two auxiliary ideals of `k[X]` attached to an ideal of `A` -/

section aux

variable (I : Ideal (CoordinateRing c))

/-- The ideal of second coordinates `{ im z : z ∈ I }`. -/
def imIdeal : Ideal k[X] where
  carrier := {p | ∃ z ∈ I, z.im = p}
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, I.add_mem hz hw, by simp⟩
  zero_mem' := ⟨0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro a _ ⟨z, hz, rfl⟩
    exact ⟨algebraMap k[X] _ a * z, I.mul_mem_left _ hz, by simp⟩

/-- The ideal `{ p : h p ∈ I }`. -/
def quotIdeal (h : k[X]) : Ideal k[X] where
  carrier := {p | algebraMap k[X] (CoordinateRing c) (h * p) ∈ I}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, mul_add, map_add] at hp hq ⊢
    exact I.add_mem hp hq
  zero_mem' := by simp
  smul_mem' := by
    intro a p hp
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hp ⊢
    rw [mul_left_comm, map_mul]
    exact I.mul_mem_left _ hp

theorem mem_imIdeal {I : Ideal (CoordinateRing c)} {z : CoordinateRing c} (hz : z ∈ I) :
    z.im ∈ imIdeal I := ⟨z, hz, rfl⟩

/-- The contraction `I ∩ k[X]` lies in `imIdeal I`. -/
theorem mem_imIdeal_of_algebraMap_mem {I : Ideal (CoordinateRing c)} {r : k[X]}
    (hr : algebraMap k[X] _ r ∈ I) : r ∈ imIdeal I :=
  ⟨ordinate c * algebraMap k[X] _ r, I.mul_mem_left _ hr, by
    rw [im_ordinate_mul, QuadraticAlgebra.algebraMap_re]⟩

theorem imIdeal_ne_bot {I : Ideal (CoordinateRing c)} (hI : I ≠ ⊥) : imIdeal I ≠ ⊥ := by
  intro hP
  apply hI
  rw [eq_bot_iff]
  intro z hz
  have h1 : z.im = 0 := by
    have := mem_imIdeal hz
    rwa [hP, mem_bot] at this
  have h2 : z.re = 0 := by
    have := mem_imIdeal (I.mul_mem_left (ordinate c) hz)
    rwa [hP, mem_bot, im_ordinate_mul] at this
  rw [mem_bot]
  exact QuadraticAlgebra.ext h2 h1

end aux

/-! ## The Mumford form -/

/-- **Mumford form.** Every nonzero ideal of `k[X][y]/(y² − (X⁵ − c))` is
`(h) · (u, y − v)` with `h ≠ 0`, `u` monic, `deg v < deg u` and `u ∣ v² − f`. -/
theorem exists_mumford_form (I : Ideal (CoordinateRing c)) (hI : I ≠ ⊥) :
    ∃ (h u v : k[X]), h ≠ 0 ∧ u.Monic ∧ v.degree < u.degree ∧
      u ∣ v ^ 2 - branchPolynomial c ∧
      I = Ideal.span {algebraMap k[X] (CoordinateRing c) h} *
        Ideal.span {algebraMap k[X] (CoordinateRing c) u,
          ordinate c - algebraMap k[X] (CoordinateRing c) v} := by
  set ι := algebraMap k[X] (CoordinateRing c) with hι
  set y := ordinate c
  -- Step 1: the ideal of second coordinates is `(h)`, `h ≠ 0`.
  set h := Submodule.IsPrincipal.generator (imIdeal I) with hh
  have hP (p : k[X]) : p ∈ imIdeal I ↔ h ∣ p :=
    Submodule.IsPrincipal.mem_iff_generator_dvd _
  have h0 : h ≠ 0 := fun h0 =>
    imIdeal_ne_bot hI ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mpr h0)
  -- Step 2: an element `z₀ = h (y − v₀)` of `I`.
  obtain ⟨z₀, hz₀, hz₀im⟩ := Submodule.IsPrincipal.generator_mem (imIdeal I)
  obtain ⟨w, hw⟩ := (hP _).mp (mem_imIdeal (I.mul_mem_left y hz₀))
  rw [im_ordinate_mul] at hw
  set v₀ := -w
  have hz₀' : z₀ = ι h * (y - ι v₀) := by
    rw [eq_re_add_im_mul z₀, hz₀im, hw]
    simp only [v₀, map_mul, map_neg]
    ring
  -- Step 3: `{p : h p ∈ I} = (u)` with `u` monic.
  set g := Submodule.IsPrincipal.generator (quotIdeal I h)
  have hQ (p : k[X]) : p ∈ quotIdeal I h ↔ g ∣ p :=
    Submodule.IsPrincipal.mem_iff_generator_dvd _
  have hfv : branchPolynomial c - v₀ ^ 2 ∈ quotIdeal I h := by
    change ι (h * (branchPolynomial c - v₀ ^ 2)) ∈ I
    have he : ι (h * (branchPolynomial c - v₀ ^ 2)) = (y + ι v₀) * z₀ := by
      rw [hz₀', map_mul, map_sub, ← ordinate_sq]
      simp only [map_pow]
      ring
    rw [he]
    exact I.mul_mem_left _ hz₀
  have hg0 : g ≠ 0 := by
    intro hg
    have := (hQ _).mp hfv
    rw [hg, zero_dvd_iff] at this
    exact sub_sq_ne_zero v₀ this
  set u := g * C g.leadingCoeff⁻¹ with hu
  have hum : u.Monic := monic_mul_leadingCoeff_inv hg0
  have hug : u ∣ g := ⟨C g.leadingCoeff, by
    rw [hu, mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0), C_1, mul_one]⟩
  have huQ : u ∈ quotIdeal I h :=
    (quotIdeal I h).mul_mem_right _ (Submodule.IsPrincipal.generator_mem _)
  have hQu (p : k[X]) (hp : p ∈ quotIdeal I h) : u ∣ p := hug.trans ((hQ p).mp hp)
  -- Step 4: reduce `v₀` modulo `u`.
  set v := v₀ %ₘ u
  set q := v₀ /ₘ u
  have hv₀ : v₀ = v + u * q := (modByMonic_add_div v₀ u).symm
  refine ⟨h, u, v, h0, hum, degree_modByMonic_lt v₀ hum, ?_, ?_⟩
  · -- `u ∣ v² − f`
    obtain ⟨t, ht⟩ := hQu _ hfv
    refine ⟨-t - q * (2 * v + u * q), ?_⟩
    linear_combination (-1 : k[X]) * ht - (v + u * q + v₀) * hv₀
  · apply le_antisymm
    · -- `I ⊆ (h)(u, y − v)`
      intro z hz
      obtain ⟨b, hb⟩ := (hP _).mp (mem_imIdeal hz)
      have hr : ι (z.re - b * (-(h * v₀))) ∈ I := by
        have he : ι (z.re - b * (-(h * v₀))) = z - ι b * z₀ := by
          conv_rhs => rw [eq_re_add_im_mul z, hb, hz₀']
          simp only [map_sub, map_mul, map_neg]
          ring
        rw [he]
        exact I.sub_mem hz (I.mul_mem_left _ hz₀)
      obtain ⟨s, hs⟩ := (hP _).mp (mem_imIdeal_of_algebraMap_mem hr)
      have hsQ : s ∈ quotIdeal I h := by
        change ι (h * s) ∈ I
        rwa [← hs]
      obtain ⟨t, ht⟩ := hQu _ hsQ
      have hzre : z.re = h * (u * t) - b * h * v₀ := by
        linear_combination hs + ht * h
      have hzf : z = ι h * (ι (t - b * q) * ι u + ι b * (y - ι v)) := by
        rw [eq_re_add_im_mul z, hzre, hb, hv₀]
        simp only [map_sub, map_mul, map_add]
        ring
      rw [hzf]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩)
    · -- `(h)(u, y − v) ⊆ I`
      rw [Ideal.mul_le]
      intro a ha e he
      obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.mp he
      have h1 : ι h * ι u ∈ I := by rw [← map_mul]; exact huQ
      have h2 : ι h * (y - ι v) ∈ I := by
        have he2 : ι h * (y - ι v) = z₀ + ι (h * u) * ι q := by
          rw [hz₀', hv₀]
          simp only [map_add, map_mul]
          ring
        rw [he2]
        exact I.add_mem hz₀ (I.mul_mem_right _ huQ)
      have he3 : a' * ι h * (α * ι u + β * (y - ι v)) =
          a' * α * (ι h * ι u) + a' * β * (ι h * (y - ι v)) := by ring
      rw [he3]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)

end Proofs.Beal.ElevenMumfordForm
