module

public import Proofs.Beal.ElevenLocalSupport
public import Proofs.Beal.ElevenMumfordKummer
public import Proofs.Beal.ElevenQuadraticRoots
public import Proofs.Beal.ElevenQuadraticSupport
public import Proofs.Beal.ElevenKummerExact
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # Support of signed Mumford values

For a polynomial that splits in the degree-25 field, signed evaluation is the
product of the linear values of its roots, with multiplicities. Good primes
remain good on extension to a quadratic root field.
-/

@[expose] public section

namespace Proofs.Beal.ElevenMumfordSupport

open Polynomial IsDedekindDomain NumberField ElevenSelmerUnits ElevenLocalSupport
open scoped NumberField

local notation "L" => ElevenSelmerField
local notation "OL" => 𝓞 ElevenSelmerField
local notation "θ" => elevenSelmerTheta

/-- Both valuation units at a good C3 prime remain units at each prime above it. -/
theorem good_valuations_over {E : Type*} [Field E] [NumberField E] [Algebra L E]
    (p : HeightOneSpectrum OL) (q : HeightOneSpectrum (𝓞 E)) [q.asIdeal.LiesOver p.asIdeal]
    (hp : (110 : OL) ∉ p.asIdeal) :
    q.valuation E (algebraMap L E θ) = 1 ∧ q.valuation E 5 = 1 := by
  obtain ⟨h5,hθ,_⟩ := good_valuations p hp
  constructor
  · rw [← HeightOneSpectrum.valuation_liesOver E p q θ, hθ, one_pow]
  · have h := HeightOneSpectrum.valuation_liesOver E p q (5 : L)
    rw [h5, one_pow, map_ofNat] at h
    exact h.symm

private theorem signed_eval_roots {F : Type*} [Field F] {u : F[X]} (hu : u.Monic)
    (hs : u.Splits) (t : F) :
    (-1)^u.natDegree * u.eval t = (u.roots.map (· - t)).prod := by
  rw [hs.natDegree_eq_card_roots, hs.eval_eq_prod_roots_of_monic hu]
  generalize u.roots = rs
  induction rs using Multiset.induction with
  | empty => simp
  | cons a rs ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    rw [← ih]
    ring

private theorem roots_even (p : HeightOneSpectrum OL) (hp : (110 : OL) ∉ p.asIdeal)
    (roots : Multiset L) (z : Lˣ) (hz : (z : L) = (roots.map (· - θ)).prod)
    (hpoints : ∀ r ∈ roots, ∃ y : L, y^2 = r^5-θ^5) : 2 ∣ ord p z := by
  classical
  induction roots using Multiset.induction generalizing z with
  | empty =>
    have h : z = 1 := Units.ext (by simpa using hz)
    simp [h]
  | cons r roots ih =>
    have he : (z : L) = (r-θ)*(roots.map (· - θ)).prod := by simpa using hz
    have hn : (r-θ)*(roots.map (· - θ)).prod ≠ 0 := he ▸ z.ne_zero
    let a := Units.mk0 (r-θ) (left_ne_zero_of_mul hn)
    let b := Units.mk0 (roots.map (· - θ)).prod (right_ne_zero_of_mul hn)
    have hprod : z = a*b := Units.ext he
    rw [hprod, ord_mul]
    obtain ⟨y,hy⟩ := hpoints r (Multiset.mem_cons_self _ _)
    obtain ⟨h5,hθ,_⟩ := good_valuations p hp
    apply dvd_add (point_order_even p a hθ h5 (y := y) (by simpa [a] using hy))
    exact ih b rfl (fun s hs ↦ hpoints s (Multiset.mem_cons_of_mem hs))

/-- A split polynomial in a Mumford pair gives a supported signed class, including repeated roots. -/
theorem split_supported {u v : L[X]} (hu : u.Monic) (hs : u.Splits)
    (hd : u ∣ (X^5-C (θ^5)) - v^2) (z : Lˣ)
    (hz : (z : L) = (-1)^u.natDegree * u.eval θ) :
    squareClass L z ∈ Supported elevenSelmerSupport := by
  rw [squareClass_mem_elevenSelmerSupport_iff]
  intro p hp
  apply roots_even p hp u.roots z (hz.trans (signed_eval_roots hu hs θ))
  intro r hr
  refine ⟨v.eval r, ?_⟩
  have hr' : X - C r ∣ u := dvd_iff_isRoot.mpr ((mem_roots hu.ne_zero).mp hr)
  have h := dvd_iff_isRoot.mp (hr'.trans hd)
  change (((X^5-C (θ^5))-v^2).eval r) = 0 at h
  rw [eval_sub, eval_sub, eval_pow, eval_X, eval_C, eval_pow, sub_eq_zero] at h
  exact h.symm

private theorem splits_or_irreducible_quadratic {F : Type*} [Field F] {u : F[X]}
    (hu : u.Monic) (hd : u.natDegree ≤ 2) :
    u.Splits ∨ (u.natDegree = 2 ∧ Irreducible u) := by
  by_cases hle : u.natDegree ≤ 1
  · exact Or.inl (.of_natDegree_le_one_of_monic hle hu)
  have h2 : u.natDegree = 2 := by omega
  by_cases hirr : Irreducible u
  · exact Or.inr ⟨h2,hirr⟩
  left
  have hroots : u.roots ≠ 0 := mt (hu.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega)).mpr hirr
  obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero hroots
  have hdvd := dvd_iff_isRoot.mpr ((mem_roots hu.ne_zero).mp hr)
  obtain ⟨w, hw⟩ := hdvd
  have hwmon : w.Monic := (monic_X_sub_C r).of_mul_monic_left (hw ▸ hu)
  have hdeg := congrArg natDegree hw
  rw [natDegree_mul (X_sub_C_ne_zero _) hwmon.ne_zero, natDegree_X_sub_C] at hdeg
  rw [hw]
  exact (Splits.X_sub_C r).mul (.of_natDegree_le_one_of_monic (by omega) hwmon)

/-- Every monic Mumford pair of degree at most two in the descent field gives a supported value. -/
theorem reduced_supported {u v : L[X]} (hu : u.Monic) (hdeg : u.natDegree ≤ 2)
    (hd : u ∣ (X^5-C (θ^5)) - v^2) (z : Lˣ)
    (hz : (z : L) = (-1)^u.natDegree * u.eval θ) :
    squareClass L z ∈ Supported elevenSelmerSupport := by
  rcases splits_or_irreducible_quadratic hu hdeg with hs | ⟨h2, hirr⟩
  · exact split_supported hu hs hd z hz
  classical
  let E := AdjoinRoot u
  let : Fact (Irreducible u) := ⟨hirr⟩
  let : FiniteDimensional L E := (AdjoinRoot.powerBasis hu.ne_zero).finite
  let : NumberField E :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap L E).injective
      to_finiteDimensional := Module.Finite.trans L E }
  let r : E := AdjoinRoot.root u - algebraMap L E θ
  have hn : Algebra.norm L r = (z : L) := by
    calc Algebra.norm L r = u.eval θ := ElevenQuadraticRoots.norm_root_sub hu h2 θ
         _ = (z : L) := by rw [hz, h2]; ring
  have hr : r ≠ 0 := by
    intro hr
    exact z.ne_zero (by simpa [hr] using hn.symm)
  let R := Units.mk0 r hr
  have hz' : Units.map (Algebra.norm L) R = z := Units.ext hn
  rw [squareClass_mem_elevenSelmerSupport_iff]
  intro p hp
  rw [← hz']
  apply ElevenQuadraticSupport.relativeNorm_order_even
  intro q hq
  have : q.asIdeal.LiesOver p.asIdeal := by rw [← hq]; exact ⟨rfl⟩
  obtain ⟨hθ,h5⟩ := good_valuations_over p q hp
  apply point_order_even q R hθ h5 (y := AdjoinRoot.mk u v)
  change _ = ((AdjoinRoot.root u - algebraMap L E θ) + algebraMap L E θ)^5 - _
  rw [sub_add_cancel]
  exact ElevenQuadraticRoots.root_point hd

open ElevenAffineRing ElevenMumfordKummer
local notation "K" => ElevenRealField
local notation "ι" => algebraMap ElevenRealField ElevenSelmerField
local notation "F" => branchPolynomial elevenCurveConstant

local instance : Fact (Irreducible F) := ⟨elevenCurve_quintic_irreducible⟩

/-- The actual signed unit in B45 is supported for each reduced pair on the C3 model. -/
theorem mumfordUnit_supported {u v : K[X]} (hu : u.Monic) (hdeg : u.natDegree ≤ 2)
    (hd : u ∣ F - v^2) :
    squareClass L (Units.map elevenCurveRootEquiv.toRingHom.toMonoidHom
      (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero)) ∈ Supported elevenSelmerSupport := by
  let Q := u.map ι
  have hQ : Q.natDegree = u.natDegree := hu.natDegree_map ι
  have hcurve : Q ∣ (X^5-C (θ^5)) - (v.map ι)^2 := by
    have h := map_dvd (Polynomial.mapRingHom ι) hd
    change u.map ι ∣ (F - v^2).map ι at h
    simpa only [Q, branchPolynomial, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, elevenSelmerTheta_pow] using h
  apply reduced_supported (u := Q) (hu.map _) (by omega) hcurve
  change elevenCurveRootEquiv (mumfordUnit (c := elevenCurveConstant) u hu.ne_zero : AdjoinRoot F) = _
  rw [mumfordUnit_val hu (by omega), map_mul, map_pow, map_neg, map_one, hQ]
  change (-1 : L)^u.natDegree * aeval θ u = (-1)^u.natDegree * (u.map ι).eval θ
  rw [eval_map_algebraMap]

/-- Every global affine ideal class has Kummer image in the square classes supported above 110. -/
theorem elevenKummerHom_supported (M : ClassGroup (CoordinateRing elevenCurveConstant)) :
    ElevenKummerHom.elevenKummerHom M ∈ Supported elevenSelmerSupport := by
  obtain ⟨u,v,hu,hdeg,_,hd,hM⟩ := ElevenKummerExact.exists_reduced_kummer_value M
  rw [hM]
  exact mumfordUnit_supported hu hdeg hd

end Proofs.Beal.ElevenMumfordSupport
