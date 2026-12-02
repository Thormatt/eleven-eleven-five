module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # The two-sheet ideal calculation for chart doubling

The chart is `W²+W=F`. A root of this equation modulo its norm polynomial,
separated from the conjugate root by a unit, splits the coordinate algebra
modulo that polynomial. Sheet ideals are pulled back through this splitting.
Equality of the principal norm and the two coordinate ideals of the chart
function suffice for the full doubling ideal identity, including repeated roots.
-/

@[expose] public section

namespace Proofs.Beal.ElevenChartIdealIdentity

open Ideal
open scoped nonZeroDivisors

variable {D R A : Type*} [CommRing D] [CommRing R] [CommRing A]

/-- The good model, with basis 1,W and W² = F−W. -/
abbrev ChartRing (F : D) := QuadraticAlgebra D F (-1)

/-- Evaluation in one sheet of the good model after applying the coefficient map. -/
def evalSheet (φ : D →+* R) (F : D) (w : R) (hw : w^2+w = φ F) : ChartRing F →+* R where
  toFun z := φ z.re + φ z.im*w
  map_zero' := by change φ 0 + φ 0*w = 0; simp
  map_one' := by change φ 1 + φ 0*w = 1; simp
  map_add' x y := by
    change φ (x.re+y.re) + φ (x.im+y.im)*w = _
    simp only [map_add]
    ring
  map_mul' x y := by
    change φ (x.re*y.re+F*x.im*y.im) + φ (x.re*y.im+x.im*y.re+(-1)*x.im*y.im)*w = _
    simp only [map_add, map_mul, map_neg, map_one]
    linear_combination -(φ x.im * φ y.im) * hw

/-- Evaluate on the selected root and on its conjugate. -/
def splitMap (φ : D →+* R) (F : D) (w : R) (hw : w^2+w = φ F) :
    ChartRing F →+* R × R :=
  (evalSheet φ F w hw).prod (evalSheet φ F (-1-w) (by linear_combination hw))

@[simp] theorem splitMap_apply (φ : D →+* R) (F : D) (w : R) (hw) (z : ChartRing F) :
    splitMap φ F w hw z = (φ z.re + φ z.im*w, φ z.re + φ z.im*(-1-w)) := rfl

@[simp] theorem splitMap_base (φ : D →+* R) (F : D) (w : R) (hw) (x : D) :
    splitMap φ F w hw (algebraMap D _ x) = (φ x, φ x) := by simp

/-- The quadratic involution exchanges the two components, including on nilpotents. -/
theorem splitMap_star (φ : D →+* R) (F : D) (w : R) (hw) (z : ChartRing F) :
    let q := splitMap φ F w hw
    q (star z) = ((q z).2, (q z).1) := by
  ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] <;> ring

/-- Interpolation on the two sheets is possible when their difference 2w+1 is a unit. -/
theorem splitMap_surjective (φ : D →+* R) (hφ : Function.Surjective φ) (F : D)
    (w : R) (hw : w^2+w = φ F) (hsep : IsUnit (2*w+1)) :
    Function.Surjective (splitMap φ F w hw) := by
  rintro ⟨x,y⟩
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hsep
  obtain ⟨i,hi⟩ := hφ ((x-y)*t)
  obtain ⟨r,hr⟩ := hφ (x-(x-y)*t*w)
  refine ⟨⟨r,i⟩, Prod.ext ?_ ?_⟩
  · change φ r + φ i*w = x
    rw [hr,hi]; ring
  · change φ r + φ i*(-1-w) = y
    rw [hr,hi]
    linear_combination -(x-y)*ht

/-- The splitting has precisely the extended coefficient kernel. -/
theorem ker_splitMap (φ : D →+* R) (F N : D) (w : R) (hw : w^2+w = φ F)
    (hsep : IsUnit (2*w+1)) (hk : RingHom.ker φ = span {N}) :
    RingHom.ker (splitMap φ F w hw) = span {algebraMap D (ChartRing F) N} := by
  apply le_antisymm
  · intro z hz
    change splitMap φ F w hw z = 0 at hz
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    change φ z.re + φ z.im*w = 0 at h₁
    change φ z.re + φ z.im*(-1-w) = 0 at h₂
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hsep
    have him : φ z.im = 0 := by linear_combination t*(h₁-h₂) - φ z.im*ht
    have hre : φ z.re = 0 := by simpa [him] using h₁
    have part {r : D} (hr : φ r = 0) : N ∣ r := by
      apply Ideal.mem_span_singleton.mp
      rw [← hk]
      exact hr
    obtain ⟨a,ha⟩ := part hre
    obtain ⟨b,hb⟩ := part him
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨a,b⟩, ?_⟩
    ext <;> simp [ha,hb]
  · rw [span_singleton_le_iff_mem]
    have hN : φ N = 0 := by
      change N ∈ RingHom.ker φ
      rw [hk]
      exact mem_span_singleton_self _
    change splitMap φ F w hw (algebraMap D _ N) = 0
    simp [hN]

/-- In particular the split evaluation gives an equivalence on the actual quotient. -/
noncomputable def splitQuotientEquiv (F N : D) (w : D ⧸ span {N})
    (hw : w^2+w = Ideal.Quotient.mk (span {N}) F) (hsep : IsUnit (2*w+1)) :
    ChartRing F ⧸ span {algebraMap D (ChartRing F) N} ≃+*
      (D ⧸ span {N}) × (D ⧸ span {N}) := by
  let φ := Ideal.Quotient.mk (span {N})
  let q := splitMap φ F w hw
  have hk : RingHom.ker q = span {algebraMap D (ChartRing F) N} :=
    ker_splitMap φ F N w hw hsep (Ideal.mk_ker)
  exact (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := q) (splitMap_surjective φ Ideal.Quotient.mk_surjective _ _ _ hsep))

/-- The two factors of the split quotient impose independent vanishing conditions. -/
def plusIdeal (q : A →+* R × R) (h : R) : Ideal A := ((span {h}).prod ⊤).comap q

def minusIdeal (q : A →+* R × R) (h : R) : Ideal A := ((⊤ : Ideal R).prod (span {h})).comap q

private theorem product_of_spans (x y : R) :
    (span {x}).prod (span {y}) = span {(x,y)} := by
  rw [← Ideal.span_prod (iff_of_true (Set.singleton_nonempty _) (Set.singleton_nonempty _)),
    Set.singleton_prod_singleton]

private theorem recover_ideal (q : A →+* R × R) (hq : Function.Surjective q)
    (I : Ideal A) (hk : RingHom.ker q ≤ I) : (I.map q).comap q = I := by
  rw [Ideal.comap_map_of_surjective _ hq, ← RingHom.ker_eq_comap_bot, sup_of_le_left hk]

/-- A split image of a principal ideal recovers the full ideal product whenever both
sides contain the kernel. The three abscissa factors can share roots. -/
theorem split_ideal_identity (q : A →+* R × R) (hq : Function.Surjective q)
    (g : A) (u s v : R) (I J T : Ideal A)
    (hI : I.map q = (span {u}).prod ⊤) (hJ : J.map q = (⊤ : Ideal R).prod (span {s}))
    (hT : T.map q = (⊤ : Ideal R).prod (span {v}))
    (hg : (span {g}).map q = (span {u^2}).prod (span {s^2*v}))
    (hkg : RingHom.ker q ≤ span {g}) (hkprod : RingHom.ker q ≤ I^2*J^2*T) :
    span {g} = I^2*J^2*T := by
  rw [← recover_ideal q hq _ hkg, ← recover_ideal q hq _ hkprod]
  congr 1
  rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hI, hJ, hT, hg]
  simp only [← Ideal.span_singleton_one, product_of_spans, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton]
  congr 2; ext <;> simp

/-- A graph representative computed modulo h gives the usual two generators
(h,W−r) in the quadratic coordinate ring. Only congruence modulo h is needed. -/
theorem evalSheet_comap_span (φ : D →+* R) (hφ : Function.Surjective φ)
    (F N h r : D) (w : R) (hw : w^2+w = φ F) (hk : RingHom.ker φ = span {N})
    (hd : h ∣ N) (hr : φ h ∣ w-φ r) :
    (span {φ h}).comap (evalSheet φ F w hw) =
      span {algebraMap D (ChartRing F) h, QuadraticAlgebra.omega - algebraMap D _ r} := by
  let ι := algebraMap D (ChartRing F)
  let Z : ChartRing F := QuadraticAlgebra.omega - ι r
  let I := span {ι h, Z}
  have hmem : ι h ∈ I := Ideal.subset_span (by simp)
  have zmem : Z ∈ I := Ideal.subset_span (by simp)
  have descend {c : D} (hc : φ h ∣ φ c) : h ∣ c := by
    obtain ⟨t,ht⟩ := hc
    obtain ⟨a,rfl⟩ := hφ t
    have h0 : c-h*a ∈ RingHom.ker φ := by
      change φ (c-h*a) = 0
      rw [map_sub, map_mul, ht, sub_self]
    rw [hk, mem_span_singleton] at h0
    obtain ⟨v,hv⟩ := hd.trans h0
    exact ⟨v+a, by linear_combination hv⟩
  apply le_antisymm
  · intro z hz
    change φ z.re + φ z.im*w ∈ span {φ h} at hz
    obtain ⟨t,ht⟩ := mem_span_singleton.mp hz
    obtain ⟨j,hj⟩ := hr
    have hcoeff : φ h ∣ φ (z.re+z.im*r) := by
      refine ⟨t-φ z.im*j, ?_⟩
      rw [map_add,map_mul]
      linear_combination ht - φ z.im*hj
    obtain ⟨l,hl⟩ := descend hcoeff
    have hm : ι (z.re+z.im*r) ∈ I := by
      rw [hl,map_mul]
      exact I.mul_mem_right _ hmem
    have he : z = ι (z.re+z.im*r) + ι z.im*Z := by
      ext <;> simp [ι,Z]
    rw [he]
    exact I.add_mem hm (I.mul_mem_left _ zmem)
  · rw [span_le]
    rintro y (rfl | hy)
    · change φ h + φ 0*w ∈ span {φ h}
      simp
    · obtain rfl := Set.mem_singleton_iff.mp hy
      change evalSheet φ F w hw (QuadraticAlgebra.omega - ι r) ∈ span {φ h}
      rw [map_sub]
      change (φ 0 + φ 1*w) - (φ r + φ 0*w) ∈ span {φ h}
      simpa [mem_span_singleton] using hr

theorem plusIdeal_eq_graph (φ : D →+* R) (hφ : Function.Surjective φ)
    (F N h r : D) (w : R) (hw : w^2+w = φ F) (hk : RingHom.ker φ = span {N})
    (hd : h ∣ N) (hr : φ h ∣ w-φ r) :
    plusIdeal (splitMap φ F w hw) (φ h) =
      span {algebraMap D (ChartRing F) h, QuadraticAlgebra.omega - algebraMap D _ r} := by
  rw [← evalSheet_comap_span φ hφ F N h r w hw hk hd hr]
  ext z
  exact and_iff_left trivial

theorem minusIdeal_eq_graph (φ : D →+* R) (hφ : Function.Surjective φ)
    (F N h r : D) (w : R) (hw : w^2+w = φ F) (hk : RingHom.ker φ = span {N})
    (hd : h ∣ N) (hr : φ h ∣ (-1-w)-φ r) :
    minusIdeal (splitMap φ F w hw) (φ h) =
      span {algebraMap D (ChartRing F) h, QuadraticAlgebra.omega - algebraMap D _ r} := by
  rw [← evalSheet_comap_span φ hφ F N h r (-1-w) (by linear_combination hw) hk hd hr]
  ext z
  exact and_iff_right trivial

/-- In the actual quadratic algebra the norm identity supplies both kernel inclusions.
The remaining input is the sheet of each factor of the principal ideal of g. -/
theorem chart_ideal_identity (φ : D →+* R) (hφ : Function.Surjective φ) (F u s v : D)
    (w : R) (hw : w^2+w = φ F) (hsep : IsUnit (2*w+1)) (g : ChartRing F)
    (hnorm : g.norm = u^2*s^2*v) (hk : RingHom.ker φ = span {g.norm})
    (hg : (span {g}).map (splitMap φ F w hw) = (span {(φ u)^2}).prod (span {(φ s)^2*φ v})) :
    let q := splitMap φ F w hw
    span {g} = (plusIdeal q (φ u))^2 * (minusIdeal q (φ s))^2 * minusIdeal q (φ v) := by
  let q := splitMap φ F w hw
  have hq := splitMap_surjective φ hφ F w hw hsep
  apply split_ideal_identity q hq g (φ u) (φ s) (φ v)
  · exact Ideal.map_comap_of_surjective _ hq _
  · exact Ideal.map_comap_of_surjective _ hq _
  · exact Ideal.map_comap_of_surjective _ hq _
  · exact hg
  · rw [ker_splitMap φ F _ w hw hsep hk, span_singleton_le_iff_mem,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [ker_splitMap φ F _ w hw hsep hk, span_singleton_le_iff_mem, hnorm,
      map_mul, map_mul, map_pow, map_pow]
    apply Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow _ _) (Ideal.pow_mem_pow _ _))
    all_goals simp [plusIdeal, minusIdeal, Ideal.mem_comap]

/-- In a quotient by (ab), the annihilator of the image of a is generated by
the image of b. Cancellation takes place in the original domain. -/
theorem annihilator_in_principal_quotient [IsDomain A] (f : A →+* R)
    (hf : Function.Surjective f) (a b : A) (ha : a ≠ 0) (hk : RingHom.ker f = span {a*b})
    (y : R) : f a*y = 0 ↔ f b ∣ y := by
  obtain ⟨x,rfl⟩ := hf y
  constructor
  · intro hy
    have hker : a*x ∈ RingHom.ker f := by
      change f (a*x) = 0
      rwa [map_mul]
    rw [hk, mem_span_singleton] at hker
    obtain ⟨c,hc⟩ := hker
    rw [mul_assoc] at hc
    exact ⟨f c, by rw [mul_left_cancel₀ ha hc, map_mul]⟩
  · rintro ⟨c,hc⟩
    have hz : f (a*b) = 0 := by
      change a*b ∈ RingHom.ker f
      rw [hk]
      exact mem_span_singleton_self _
    rw [hc, ← mul_assoc, ← map_mul, hz, zero_mul]

private theorem annihilator_of_same_span {a b y : R} (h : span {a} = span {b}) :
    a*y = 0 ↔ b*y = 0 := by
  have transfer {a b : R} (hd : a ∣ b) (hz : a*y = 0) : b*y = 0 := by
    obtain ⟨c,rfl⟩ := hd
    rw [mul_right_comm, hz, zero_mul]
  constructor
  · apply transfer
    apply mem_span_singleton.mp
    rw [h]
    exact mem_span_singleton_self _
  · apply transfer
    apply mem_span_singleton.mp
    rw [← h]
    exact mem_span_singleton_self _

/-- The first-sheet ideal determines the second. This uses g times its conjugate
equal to the modulus, and requires no relative primality between the factors. -/
theorem conjugate_sheet_of_first [IsDomain D] (φ : D →+* R) (hφ : Function.Surjective φ)
    (F a b : D) [IsDomain (ChartRing F)] (w : R) (hw : w^2+w = φ F) (hsep : IsUnit (2*w+1))
    (g : ChartRing F) (hg : g ≠ 0) (ha : a ≠ 0) (hnorm : g.norm = a*b)
    (hk : RingHom.ker φ = span {g.norm})
    (hplus : span {((splitMap φ F w hw) g).1} = span {φ a}) :
    let q := splitMap φ F w hw
    (span {g}).map q = (span {φ a}).prod (span {φ b}) := by
  let q := splitMap φ F w hw
  have hq := splitMap_surjective φ hφ F w hw hsep
  have hker : RingHom.ker q = span {g * star g} := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact ker_splitMap φ F _ w hw hsep hk
  have hswap : q (star g) = ((q g).2,(q g).1) := splitMap_star _ _ _ _ _
  have hminus : span {(q g).2} = span {φ b} := by
    ext y
    rw [mem_span_singleton, mem_span_singleton]
    have hcross := annihilator_in_principal_quotient q hq g (star g) hg hker (y,0)
    have hpair : q g*(y,0) = 0 ↔ (q g).1*y = 0 := by
      constructor
      · exact fun he => congrArg Prod.fst he
      · intro he
        exact Prod.ext he (mul_zero _)
    have hd : q (star g) ∣ (y,0) ↔ (q g).2 ∣ y := by
      rw [hswap]
      constructor
      · rintro ⟨c,hc⟩
        exact ⟨c.1,congrArg Prod.fst hc⟩
      · rintro ⟨c,hc⟩
        exact ⟨(c,0),Prod.ext hc (mul_zero _).symm⟩
    rw [hpair, hd] at hcross
    exact hcross.symm.trans ((annihilator_of_same_span hplus).trans
      (annihilator_in_principal_quotient φ hφ a b ha (hnorm ▸ hk) y))
  change (span {g}).map q = _
  rw [Ideal.map_span, Set.image_singleton, ← hplus, ← hminus, product_of_spans]

/-- Opposite sheet ideals with the same abscissa polynomial multiply to that
polynomial's ordinary principal ideal, even when the polynomial has repeated factors. -/
theorem complementary_sheet_product (φ : D →+* R) (hφ : Function.Surjective φ)
    (F N h : D) (w : R) (hw : w^2+w = φ F) (hsep : IsUnit (2*w+1))
    (hk : RingHom.ker φ = span {N}) (hd : h ∣ N) :
    let q := splitMap φ F w hw
    plusIdeal q (φ h) * minusIdeal q (φ h) = span {algebraMap D (ChartRing F) h} := by
  let q := splitMap φ F w hw
  have hq := splitMap_surjective φ hφ F w hw hsep
  let I := plusIdeal q (φ h)
  let J := minusIdeal q (φ h)
  change I*J = _
  have hcop : I ⊔ J = ⊤ := by
    obtain ⟨z,hz⟩ := hq (0,1)
    have hplus : z ∈ I := by
      change q z ∈ (span {φ h}).prod ⊤
      rw [hz]; simp
    have hminus : 1-z ∈ J := by
      change q (1-z) ∈ (⊤ : Ideal R).prod (span {φ h})
      rw [map_sub,map_one,hz]; simp
    apply (Ideal.eq_top_iff_one _).mpr
    simpa using (I ⊔ J).add_mem (show z ∈ I ⊔ J from (le_sup_left : I ≤ I ⊔ J) hplus)
      (show 1-z ∈ I ⊔ J from (le_sup_right : J ≤ I ⊔ J) hminus)
  rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)]
  have hinter : I ⊓ J = ((span {φ h}).prod (span {φ h})).comap q := by
    ext z
    simp [I, J, plusIdeal, minusIdeal, Ideal.mem_comap]
  rw [hinter, product_of_spans]
  have hb := splitMap_base φ F w hw h
  change q (algebraMap D _ h) = (φ h,φ h) at hb
  have hs : (span {algebraMap D (ChartRing F) h}).map q = span {q (algebraMap D _ h)} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← hb, ← hs]
  apply recover_ideal q hq
  rw [ker_splitMap φ F N w hw hsep hk, span_singleton_le_iff_mem, mem_span_singleton]
  exact map_dvd (algebraMap D (ChartRing F)) hd

/-- Removing the complementary principal pairs gives the normalized chart class equation. -/
theorem normalized_doubling [IsDedekindDomain A] (U P M V T : (Ideal A)⁰)
    (hg : Submodule.IsPrincipal ((U^2*M^2*T : (Ideal A)⁰) : Ideal A))
    (hs : Submodule.IsPrincipal ((P*M : (Ideal A)⁰) : Ideal A))
    (hv : Submodule.IsPrincipal ((V*T : (Ideal A)⁰) : Ideal A)) :
    (ClassGroup.mk0 U / (ClassGroup.mk0 P)^2)^2 =
      ClassGroup.mk0 V / (ClassGroup.mk0 P)^2 := by
  have principal_class (I : (Ideal A)⁰) (hI : (I : Ideal A).IsPrincipal) :
      ClassGroup.mk0 I = 1 := (ClassGroup.mk0_eq_one_iff I.property).mpr hI
  have hg' := principal_class (U^2*M^2*T) hg
  have hs' := principal_class (P*M) hs
  have hv' := principal_class (V*T) hv
  simp only [map_mul, map_pow] at hg' hs' hv'
  have hm : ClassGroup.mk0 M = (ClassGroup.mk0 P)⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr (by rw [mul_comm]; exact hs')
  have ht : ClassGroup.mk0 T = (ClassGroup.mk0 V)⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr (by rw [mul_comm]; exact hv')
  rw [hm,ht] at hg'
  have he : ClassGroup.mk0 U^2 * (ClassGroup.mk0 P)⁻¹^2 = ClassGroup.mk0 V :=
    by simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using
         congrArg (fun x => x * ClassGroup.mk0 V) hg'
  calc
    _ = (ClassGroup.mk0 U^2 * (ClassGroup.mk0 P)⁻¹^2) / (ClassGroup.mk0 P)^2 := by
      simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
      ac_rfl
    _ = _ := by rw [he]

/-- The normalized identity for actual nonzero sheet ideals. The generator's norm
and its two sheet factors are the required inputs from the interpolation calculation. -/
theorem chart_class_doubling (φ : D →+* R) (hφ : Function.Surjective φ) (F u s v : D)
    [IsDedekindDomain (ChartRing F)] (w : R) (hw : w^2+w = φ F) (hsep : IsUnit (2*w+1))
    (g : ChartRing F) (hnorm : g.norm = u^2*s^2*v) (hk : RingHom.ker φ = span {g.norm})
    (hg : (span {g}).map (splitMap φ F w hw) = (span {(φ u)^2}).prod (span {(φ s)^2*φ v}))
    (U P M V T : (Ideal (ChartRing F))⁰)
    (hU : (U : Ideal _) = plusIdeal (splitMap φ F w hw) (φ u))
    (hP : (P : Ideal _) = plusIdeal (splitMap φ F w hw) (φ s))
    (hM : (M : Ideal _) = minusIdeal (splitMap φ F w hw) (φ s))
    (hV : (V : Ideal _) = plusIdeal (splitMap φ F w hw) (φ v))
    (hT : (T : Ideal _) = minusIdeal (splitMap φ F w hw) (φ v)) :
    (ClassGroup.mk0 U / (ClassGroup.mk0 P)^2)^2 =
      ClassGroup.mk0 V / (ClassGroup.mk0 P)^2 := by
  apply normalized_doubling U P M V T
  · refine ⟨g, ?_⟩
    change (U : Ideal _)^2*(M : Ideal _)^2*(T : Ideal _) = span {g}
    rw [hU,hM,hT]
    exact (chart_ideal_identity φ hφ F u s v w hw hsep g hnorm hk hg).symm
  · refine ⟨algebraMap D _ s, ?_⟩
    change (P : Ideal (ChartRing F))*(M : Ideal (ChartRing F)) = span {algebraMap D _ s}
    rw [hP,hM]
    apply complementary_sheet_product φ hφ F g.norm s w hw hsep hk
    exact ⟨u^2*s*v, by rw [hnorm]; ring⟩
  · refine ⟨algebraMap D _ v, ?_⟩
    change (V : Ideal (ChartRing F))*(T : Ideal (ChartRing F)) = span {algebraMap D _ v}
    rw [hV,hT]
    apply complementary_sheet_product φ hφ F g.norm v w hw hsep hk
    exact ⟨u^2*s^2, by rw [hnorm]; ring⟩

/-- The normalized chart doubling theorem with only the first sheet supplied. -/
theorem chart_class_doubling_one_sheet [IsDomain D] (φ : D →+* R) (hφ : Function.Surjective φ)
    (F u s v : D) [IsDedekindDomain (ChartRing F)] (w : R) (hw : w^2+w = φ F)
    (hsep : IsUnit (2*w+1)) (g : ChartRing F) (hg0 : g ≠ 0) (hu : u ≠ 0)
    (hnorm : g.norm = u^2*s^2*v) (hk : RingHom.ker φ = span {g.norm})
    (hplus : span {((splitMap φ F w hw) g).1} = span {(φ u)^2})
    (U P M V T : (Ideal (ChartRing F))⁰)
    (hU : (U : Ideal _) = plusIdeal (splitMap φ F w hw) (φ u))
    (hP : (P : Ideal _) = plusIdeal (splitMap φ F w hw) (φ s))
    (hM : (M : Ideal _) = minusIdeal (splitMap φ F w hw) (φ s))
    (hV : (V : Ideal _) = plusIdeal (splitMap φ F w hw) (φ v))
    (hT : (T : Ideal _) = minusIdeal (splitMap φ F w hw) (φ v)) :
    (ClassGroup.mk0 U / (ClassGroup.mk0 P)^2)^2 =
      ClassGroup.mk0 V / (ClassGroup.mk0 P)^2 := by
  have hfull : (span {g}).map (splitMap φ F w hw) =
      (span {(φ u)^2}).prod (span {(φ s)^2 * φ v}) := by
    have hc := conjugate_sheet_of_first φ hφ F (u^2) (s^2*v) w hw hsep g hg0 (pow_ne_zero _ hu)
      (by simpa only [mul_assoc] using hnorm) hk (by simpa only [map_pow] using hplus)
    simpa only [map_mul, map_pow] using hc
  exact chart_class_doubling φ hφ F u s v w hw hsep g hnorm hk hfull U P M V T hU hP hM hV hT

end Proofs.Beal.ElevenChartIdealIdentity
