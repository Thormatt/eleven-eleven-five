module

public import Proofs.Beal.ElevenFrobenius
public import Proofs.Beal.ElevenReductionMap
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # The four global unit classes for the real eleventh cyclotomic field -/

@[expose] public section

namespace Proofs.Beal.ElevenGlobalUnits

open NumberField
open scoped NumberField

abbrev U := (𝓞 ElevenRealField)ˣ

/-- Unit polynomials in the order tested modulo 25. -/
def unitValue {A : Type*} [CommRing A] (t : A) : Fin 4 → A
  | 0 => t^2 - 2
  | 1 => -t^4 - t^3 + 3*t^2 + 3*t
  | 2 => -t
  | 3 => -t - 1

def unitInverse {A : Type*} [CommRing A] (t : A) : Fin 4 → A
  | 0 => t^4 - 3*t^2 + t
  | 1 => -t^4 + 4*t^2 - 2
  | 2 => t^4 + t^3 - 4*t^2 - 3*t + 3
  | 3 => -t^4 + 4*t^2 - t - 2

theorem unit_mul_inverse {A : Type*} [CommRing A] (t : A)
    (h : elevenTracePolynomial t = 0) (j : Fin 4) :
    unitValue t j * unitInverse t j = 1 := by
  unfold elevenTracePolynomial at h
  fin_cases j
  · change (t^2-2)*(t^4-3*t^2+t)=1
    linear_combination (t-1)*h
  · change (-t^4-t^3+3*t^2+3*t)*(-t^4+4*t^2-2)=1
    linear_combination (t^3-3*t-1)*h
  · change (-t)*(t^4+t^3-4*t^2-3*t+3)=1
    linear_combination -h
  · change (-t-1)*(-t^4+4*t^2-t-2)=1
    linear_combination h

noncomputable def explicitUnits (j : Fin 4) : U :=
  Units.mkOfMulEqOne (unitValue elevenRealTrace j)
    (unitInverse elevenRealTrace j) (unit_mul_inverse _ elevenRealTrace_eq_zero j)

@[simp] theorem coe_explicitUnits (j : Fin 4) :
    (explicitUnits j : 𝓞 ElevenRealField) = unitValue elevenRealTrace j := rfl

private theorem unitRank : Units.rank ElevenRealField = 4 := by
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, ← IsTotallyReal.finrank,
    elevenRealField_finrank]

private abbrev CoordSpace := Fin (Units.rank ElevenRealField) → ZMod 5

private abbrev DirichletData :=
  Units.torsion ElevenRealField × (Fin (Units.rank ElevenRealField) → ℤ)

private noncomputable def expansion (u : U) : DirichletData :=
  (Units.exist_unique_eq_mul_prod ElevenRealField u).exists.choose

private theorem expansion_spec (u : U) :
    u = (expansion u).1 * ∏ i, Units.fundSystem ElevenRealField i ^ (expansion u).2 i :=
  (Units.exist_unique_eq_mul_prod ElevenRealField u).exists.choose_spec

private theorem expansion_one : expansion 1 = (1, 0) :=
  (Units.exist_unique_eq_mul_prod ElevenRealField 1).unique (expansion_spec 1) (by simp)

private theorem expansion_mul (u v : U) :
    expansion (u*v) = ((expansion u).1 * (expansion v).1, (expansion u).2 + (expansion v).2) := by
  apply (Units.exist_unique_eq_mul_prod ElevenRealField (u*v)).unique (expansion_spec (u*v))
  calc
    u*v = ((expansion u).1 * ∏ i, Units.fundSystem ElevenRealField i ^ (expansion u).2 i) *
        ((expansion v).1 * ∏ i, Units.fundSystem ElevenRealField i ^ (expansion v).2 i) :=
      congrArg₂ (· * ·) (expansion_spec u) (expansion_spec v)
    _ = _ := by simp only [Subgroup.coe_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; ac_rfl

/-- Dirichlet exponents reduced componentwise modulo five. -/
private noncomputable def log5 : Additive U →+ CoordSpace where
  toFun x j := ((expansion x.toMul).2 j : ZMod 5)
  map_zero' := by ext j; simp [expansion_one]
  map_add' x y := by ext j; simp [toMul_add, expansion_mul]

private theorem ker_log5 (u : U) (h : log5 (Additive.ofMul u) = 0) :
    ∃ w : U, u = w^5 := by
  let ζ := (expansion u).1
  let m := (expansion u).2
  have hu : u = (ζ : U) * ∏ i, Units.fundSystem ElevenRealField i ^ (m i) := expansion_spec u
  have hd (j) : (5 : ℤ) ∣ m j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h j)
  have ht : (ζ : U)^5 = (ζ : U) := by
    have hodd : Odd (Module.finrank ℚ ElevenRealField) := by rw [elevenRealField_finrank]; decide
    obtain hz | hz := Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd ζ
    · simp [hz]
    · rw [hz, show (5 : ℕ) = 4 + 1 by decide, pow_succ, show (4 : ℕ) = 2*2 by decide, pow_mul]
      simp
  refine ⟨ζ * ∏ j, Units.fundSystem ElevenRealField j ^ (m j / 5), ?_⟩
  rw [mul_pow, ht, ← Finset.prod_pow]
  conv_lhs => rw [hu]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_natCast, ← zpow_mul]
  exact congrArg (fun n : ℤ => Units.fundSystem ElevenRealField j ^ n) (Int.ediv_mul_cancel (hd j)).symm

private abbrev CoeffSpace := Fin 4 → ZMod 5

private noncomputable def word (e : CoeffSpace) : U := ∏ i, explicitUnits i ^ (e i).val

private noncomputable def matrix (e : CoeffSpace) : CoordSpace :=
  fun j => ∑ i, e i * log5 (Additive.ofMul (explicitUnits i)) j

private theorem log_word (e : CoeffSpace) : log5 (Additive.ofMul (word e)) = matrix e := by
  ext j
  simp only [word, matrix, ofMul_prod, ofMul_pow, map_sum, map_nsmul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (e i).val • (log5 (Additive.ofMul (explicitUnits i)) j) = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Four independent fifth-power classes span the global unit classes of the real quintic field. -/
theorem spans (independent : ∀ e : Fin 4 → Fin 5,
    (∃ w : U, (∏ j, explicitUnits j ^ (e j : ℕ)) = w ^ 5) → ∀ j, e j = 0) (u : U) :
    ∃ (e : Fin 4 → Fin 5) (w : U), u = (∏ j, explicitUnits j ^ (e j : ℕ)) * w ^ 5 := by
  classical
  have inj : Function.Injective matrix := by
    intro e f hef
    have hs : matrix (e - f) = 0 := by
      funext j
      change (∑ i, (e i - f i) * _) = 0
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hef j)
    have hw := ker_log5 (word (e-f)) ((log_word _).trans hs)
    have he := independent (e-f) hw
    funext i
    exact sub_eq_zero.mp (he i)
  have surj : Function.Surjective matrix := by
    apply ((Fintype.bijective_iff_injective_and_card matrix).mpr ⟨inj, ?_⟩).surjective
    simp [CoeffSpace, CoordSpace, unitRank]
  obtain ⟨e, he⟩ := surj (log5 (Additive.ofMul u))
  have hd : log5 (Additive.ofMul (u / word e)) = 0 := by
    rw [ofMul_div, map_sub, log_word, he, sub_self]
  obtain ⟨w, hw⟩ := ker_log5 _ hd
  refine ⟨e, w, ?_⟩
  exact ((div_eq_iff_eq_mul).mp hw).trans (mul_comm _ _)

open ElevenUnits

private noncomputable def reduceUnit : U →* ResidueRingˣ := Units.map elevenReduction.toMonoidHom

private theorem reduced_explicit (e : Fin 4 → Fin 5)
    (h : ((reduceUnit (∏ i, explicitUnits i ^ (e i : ℕ)) : ResidueRing) ^ 3124) = 1) :
    ∀ j, e j = 0 := by
  let φ : U →* ResidueRing := (Units.coeHom ResidueRing).comp reduceUnit
  change (φ (∏ i, explicitUnits i ^ (e i : ℕ))) ^ 3124 = 1 at h
  rw [map_prod, Fin.prod_univ_four] at h
  simp only [map_pow] at h
  have ev := eval_units residueTrace
  have herm (j : Fin 4) : φ (explicitUnits j) = unitValue residueTrace j := by
    change elevenReduction (unitValue elevenRealTrace j) = _
    fin_cases j <;> simp [unitValue, map_ofNat]
  simp only [herm] at h
  obtain ⟨h0,h1,h2,h3⟩ := residue_exponents_eq_zero (e 0) (e 1) (e 2) (e 3)
    (by simpa [unitValue, ev.1, ev.2.1, ev.2.2.1, ev.2.2.2] using h)
  intro j
  fin_cases j <;> assumption

theorem spans_unconditionally (u : U) :
    ∃ (e : Fin 4 → Fin 5) (w : U), u = (∏ j, explicitUnits j ^ (e j : ℕ)) * w ^ 5 := by
  apply spans _ u
  rintro e ⟨w, hw⟩
  apply reduced_explicit
  rw [hw, map_pow, Units.val_pow_eq_pow_val]
  exact residue_fifth_character (reduceUnit w)

/-- Reduction modulo 25 detects fifth powers among global units of the real quintic field. -/
theorem is_fifth_power_of_reduction (u : U)
    (h : ∃ z : ResidueRingˣ, elevenReduction (u : 𝓞 ElevenRealField) = (z : ResidueRing)^5) :
    ∃ w : U, u = w^5 := by
  obtain ⟨z, hz⟩ := h
  have hunit : reduceUnit u = z^5 := Units.ext hz
  obtain ⟨e,w,hu⟩ := spans_unconditionally u
  have hword : reduceUnit (∏ j, explicitUnits j ^ (e j : ℕ)) = (z / reduceUnit w)^5 := by
    rw [div_pow, eq_div_iff_mul_eq']
    simpa only [hu, map_mul, map_pow] using hunit
  have he : ∀ j, e j = 0 := by
    apply reduced_explicit
    rw [hword, Units.val_pow_eq_pow_val]
    exact residue_fifth_character (z / reduceUnit w)
  refine ⟨w, ?_⟩
  simpa only [he, Fin.val_zero, pow_zero, Finset.prod_const_one, one_mul] using hu

end Proofs.Beal.ElevenGlobalUnits
