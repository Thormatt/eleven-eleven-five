module

public import Proofs.Beal.ElevenGoodReduction
public import Proofs.Beal.ElevenDiskLog
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PowerSeries.Evaluation

/-! # The completed coefficient ring of the quintic disk integrals -/

@[expose] public section

namespace Proofs.Beal.ElevenDyadicCompletion

open NumberField Ideal ElevenGoodReduction
open scoped Topology
local notation "OK" => 𝓞 ElevenRealField

/-- Completion of the quintic integer ring at its unique dyadic prime. -/
abbrev Ring := AdicCompletion dyadicIdeal OK

/-- Reduction at the first level of the inverse system. -/
noncomputable def reduction : Ring →+* ResidueField :=
  (AdicCompletion.evalOneₐ dyadicIdeal).toRingHom

theorem reduction_surjective : Function.Surjective reduction :=
  AdicCompletion.evalOneₐ_surjective _

@[simp] theorem reduction_algebraMap (x : OK) :
    reduction (algebraMap OK Ring x) = Ideal.Quotient.mk dyadicIdeal x := rfl

noncomputable abbrev maximal : Ideal Ring := Ideal.span {(2 : Ring)}

private theorem dyadic_fg : dyadicIdeal.FG := Submodule.fg_span_singleton _

private theorem map_ideal : dyadicIdeal.map (algebraMap OK Ring) = maximal := by
  change Ideal.map _ (Ideal.span {(2 : OK)}) = Ideal.span {(2 : Ring)}
  rw [Ideal.map_span, Set.image_singleton, map_ofNat]

theorem ker_reduction : RingHom.ker reduction = maximal :=
  (AdicCompletion.ker_evalOneₐ_eq_map dyadicIdeal dyadic_fg).trans map_ideal

instance : maximal.IsMaximal := ker_reduction ▸ RingHom.ker_isMaximal_of_surjective _ reduction_surjective

instance : IsAdicComplete maximal Ring :=
  map_ideal ▸ AdicCompletion.isAdicComplete_self _ dyadic_fg

instance : IsLocalRing Ring := isLocalRing_of_isAdicComplete_maximal maximal

noncomputable instance : WithIdeal Ring := ⟨maximal⟩

theorem topology_isAdic : IsAdic maximal := rfl

instance : CompleteSpace Ring := (topology_isAdic.isAdicComplete_iff.mp inferInstance).1

instance : T2Space Ring := (topology_isAdic.isAdicComplete_iff.mp inferInstance).2

/-- Every neighbourhood of zero contains some power of 2. -/
theorem dyadic_neighborhoods (U : Set Ring) (hU : U ∈ 𝓝 0) :
    ∃ k : ℕ, ∀ y : Ring, (2 : Ring)^k ∣ y → y ∈ U := by
  obtain ⟨k, hk⟩ := (isAdic_iff.mp topology_isAdic).2 U hU
  exact ⟨k, fun y hy => hk (by simpa [maximal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hy)⟩

theorem isUnit_iff_residue_ne_zero (x : Ring) : IsUnit x ↔ reduction x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal (I := maximal) inferInstance,
      ← ker_reduction]
  rfl

theorem odd_nat_isUnit (n : ℕ) (hn : Odd n) : IsUnit (n : Ring) := by
  apply (isUnit_iff_residue_ne_zero _).mpr
  obtain ⟨a, ha⟩ := hn
  rw [map_natCast, ha]
  push_cast
  simp [show (2 : ResidueField) = 0 from CharP.cast_eq_zero _ 2]

instance : Nontrivial Ring := reduction.domain_nontrivial

instance : CharZero Ring := charZero_of_injective_algebraMap (R := OK)
  (FaithfulSMul.algebraMap_injective OK Ring)

/-- Every nonzero element has a dyadic order and a unit part. -/
theorem exists_pow_two_mul_unit {x : Ring} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Ringˣ), x = 2^n * u := by
  have hf : FiniteMultiplicity (2 : Ring) x := by
    by_contra h
    apply hx
    apply IsHausdorff.haus' (I := maximal)
    intro n
    simpa [SModEq.sub_mem, maximal, smul_eq_mul, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
      FiniteMultiplicity.not_iff_forall.mp h n
  obtain ⟨v, hv, hn⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hunit : IsUnit v := by
    apply (isUnit_iff_residue_ne_zero _).mpr
    change v ∉ RingHom.ker reduction
    simpa [ker_reduction, maximal, Ideal.mem_span_singleton] using hn
  exact ⟨_, hunit.unit, hv.trans (by rw [hunit.unit_spec])⟩

private instance : NoZeroDivisors Ring where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    obtain ⟨n, u, rfl⟩ := exists_pow_two_mul_unit hx
    have h : ((2 : OK)^n) • ((u : Ring) * y) = 0 := by
      simpa only [Algebra.smul_def, map_pow, map_ofNat, mul_assoc] using hxy
    have h' : (u : Ring) * y = 0 := (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
    simpa using congrArg (fun z : Ring => (↑u⁻¹ : Ring) * z) h'

instance : IsDomain Ring := NoZeroDivisors.to_isDomain _

/-- Two generates the maximal ideal and is a uniformizer of the completed ring. -/
theorem prime_two : Prime (2 : Ring) :=
  (Ideal.span_singleton_prime two_ne_zero).mp (inferInstance : maximal.IsMaximal).isPrime

instance : IsDiscreteValuationRing Ring := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨2, prime_two.irreducible, fun {x} hx => ?_⟩
  obtain ⟨n, u, h⟩ := exists_pow_two_mul_unit hx
  exact ⟨n, u, h.symm⟩

/-- The local field represented as the fraction field of the complete DVR. -/
abbrev LocalField := FractionRing Ring

/-- Extension of the integer-ring embedding to the quintic base field. -/
noncomputable def embed : ElevenRealField →+* LocalField :=
  IsFractionRing.lift (g := (algebraMap Ring LocalField).comp (algebraMap OK Ring))
    ((IsFractionRing.injective Ring LocalField).comp (FaithfulSMul.algebraMap_injective OK Ring))

@[simp] theorem embed_integral (x : OK) : embed (x : ElevenRealField) =
    algebraMap Ring LocalField (algebraMap OK Ring x) :=
  IsFractionRing.lift_algebraMap _ _

instance : TopologicalSpace ResidueField := ⊥

instance : DiscreteTopology ResidueField := ⟨rfl⟩

theorem continuous_reduction : Continuous reduction := by
  apply continuous_of_continuousAt_zero reduction
  rw [ContinuousAt, map_zero, nhds_discrete ResidueField, Filter.tendsto_pure]
  apply topology_isAdic.hasBasis_nhds_zero.mem_iff.mpr
  refine ⟨1, trivial, ?_⟩
  intro x hx
  change reduction x = 0
  change x ∈ RingHom.ker reduction
  rw [ker_reduction]
  simpa using hx

/-- Every nonzero rational parameter with odd denominator has an actual integral
unit part in the completed ring, including at negative parameters. -/
theorem rational_disk_parameter {z : ℚ} (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den) :
    ∃ (m : ℕ) (u : Ring), 1 ≤ m ∧ reduction u = 1 ∧
      2 * (z : LocalField) = 2^m * algebraMap Ring LocalField u := by
  obtain ⟨m, p, q, hm, hp, hq, hzq⟩ := dyadic_rational_parameter hz hd
  have hqu : IsUnit (q : Ring) := by
    apply (isUnit_iff_residue_ne_zero _).mpr
    obtain ⟨j, hj⟩ := hq
    rw [map_intCast, hj]
    push_cast
    simp [show (2 : ResidueField) = 0 from CharP.cast_eq_zero _ 2]
  let e := hqu.unit
  let u : Ring := (p : Ring) * (↑e⁻¹ : Ring)
  have hq' : (e : Ring) = q := hqu.unit_spec
  have he : (q : Ring) * u = p := by
    change (q : Ring) * ((p : Ring) * (↑e⁻¹ : Ring)) = _
    rw [← hq', mul_left_comm, Units.mul_inv, mul_one]
  refine ⟨m, u, hm, residue_of_odd_ratio reduction hp hq he, ?_⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hq0' : (q : LocalField) ≠ 0 := by exact_mod_cast hq0
  have he' := congrArg (algebraMap Ring LocalField) he
  simp only [map_mul, map_intCast] at he'
  have hu : (p : LocalField) / q = algebraMap Ring LocalField u :=
    (div_eq_iff hq0').mpr (by rw [mul_comm]; exact he'.symm)
  have hzq' : 2 * (z : LocalField) = 2^m * ((p : LocalField) / q) := by exact_mod_cast hzq
  rwa [hu] at hzq'

/-- The branch coefficient c = (2−t)/5. -/
noncomputable def coefficient : Ring :=
  algebraMap OK Ring (2 - elevenRealTrace) * (↑(odd_nat_isUnit 5 (by decide)).unit⁻¹ : Ring)

theorem five_mul_coefficient : 5 * coefficient = algebraMap OK Ring (2 - elevenRealTrace) := by
  let u := (odd_nat_isUnit 5 (by decide)).unit
  have hu : (u : Ring) = 5 := (odd_nat_isUnit 5 (by decide)).unit_spec
  change 5 * (algebraMap OK Ring _ * (↑u⁻¹ : Ring)) = _
  rw [← hu, mul_left_comm, Units.mul_inv, mul_one]

theorem reduction_coefficient : reduction coefficient = residuePi := by
  have h := congrArg reduction five_mul_coefficient
  rw [map_mul, map_ofNat, reduction_algebraMap, map_sub, map_ofNat] at h
  have h5 : (5 : ResidueField) = 1 := by
    have h2 : (2 : ResidueField) = 0 := CharP.cast_eq_zero _ 2
    linear_combination 2 * h2
  simpa [h5] using h

open PowerSeries in
/-- The two normalized integrals on the actual dyadic disk exist. Their residues
are (π,π²) at depth one and (π,0) at every greater depth. -/
theorem disk_integrals {m : ℕ} (hm : 1 ≤ m) {u : Ring} (hu : reduction u = 1) :
    ∃ (x g : Ring⟦X⟧) (L₁ L₂ : Ring),
      constantCoeff x = 1 ∧
      x^5 = 1 + C (algebraMap OK Ring (2-elevenRealTrace)) * (X+X^2) ∧ x*g = 1 ∧
      IsDyadicIntegral m u (fun n => coefficient * coeff n (g^4)) L₁ ∧
      IsDyadicIntegral m u (fun n => coefficient * coeff n (g^3-g^4)) L₂ ∧
      reduction L₁ = residuePi ∧ reduction L₂ = (if m = 1 then residuePi^2 else 0) ∧
      ¬ (2 : Ring)^(m+1) ∣ 2^m * L₁ := by
  obtain ⟨x, g, hx, he, hg⟩ := exists_eleven_disk_branch (odd_nat_isUnit 5 (by decide)) coefficient
  obtain ⟨L₁, h₁⟩ := exists_dyadic_integral odd_nat_isUnit dyadic_neighborhoods hm u
    (fun n => coefficient * coeff n (g^4))
  obtain ⟨L₂, h₂⟩ := exists_dyadic_integral odd_nat_isUnit dyadic_neighborhoods hm u
    (fun n => coefficient * coeff n (g^3-g^4))
  obtain ⟨h1, h2⟩ := eleven_disk_log_residues reduction continuous_reduction hm hu x g
    hx he hg h₁ h₂
  rw [reduction_coefficient] at h1 h2
  exact ⟨x, g, L₁, L₂, hx, five_mul_coefficient ▸ he, hg, h₁, h₂, h1, h2,
    (dyadic_log_exact_depth reduction m (h1 ▸ residuePi_ne_zero)).2⟩

open PowerSeries in
/-- At every even integral parameter, the formal branch evaluates to the unique
point of the disk with that parameter, even among points in the local field. -/
theorem value_eq_of_disk_equation {x : Ring⟦X⟧}
    (hx : x^5 = 1 + C (algebraMap OK Ring (2-elevenRealTrace)) * (X+X^2))
    {w : Ring} (hw : (2 : Ring) ∣ w) {v : LocalField}
    (hv : v^5 = algebraMap Ring LocalField
      (1 + algebraMap OK Ring (2-elevenRealTrace) * (w+w^2))) :
    algebraMap Ring LocalField (eval₂ (RingHom.id Ring) w x) = v := by
  have hw' : w ∈ maximal := Ideal.mem_span_singleton.mpr hw
  have he : HasEval w := WithIdeal.isTopologicallyNilpotent_of_mem hw'
  let φ : Ring⟦X⟧ →+* Ring := eval₂Hom (φ := RingHom.id Ring) continuous_id he
  have hC (a : Ring) : φ (C a) = a := by simp [φ, coe_eval₂Hom]
  have hX : φ X = w := by simp [φ, coe_eval₂Hom]
  have hcurve := congrArg φ hx
  simp only [map_pow, map_add, map_one, map_mul, hC, hX] at hcurve
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := Ring) (by decide : 0 < 5) (hv ▸ isIntegral_algebraMap)
  have hbeq : (φ x)^5 = b^5 := by
    apply (IsFractionRing.injective Ring LocalField)
    rw [hcurve, ← hv, map_pow, hb]
  have hw0 : reduction w = 0 := by
    change w ∈ RingHom.ker reduction
    rw [ker_reduction]
    exact hw'
  have hres : reduction (φ x) = 1 := by
    apply fifth_root_one_residue_32 (by rw [← Nat.card_eq_fintype_card, residueField_card])
    simpa [map_pow, hw0] using congrArg reduction hcurve
  have hres' : reduction b = 1 := by
    apply fifth_root_one_residue_32 (by rw [← Nat.card_eq_fintype_card, residueField_card])
    rw [← map_pow, ← hbeq, map_pow, hres, one_pow]
  have heq := unique_disk_fifth_root reduction hres hres' hbeq
  have hval : φ x = eval₂ (RingHom.id Ring) w x := congrFun (coe_eval₂Hom _ _) x
  rw [← hval, heq, hb]

open PowerSeries in
/-- An actual quintic-field point on the rational disk evaluates on the same
branch used for the integrals. The first unnormalized integral has exact
dyadic order m. -/
theorem global_disk_integrals {v : ElevenRealField} {z : ℚ}
    (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement) * (2 * (z : ElevenRealField)) *
      (2*(z : ElevenRealField)+1) = v^5-1) :
    ∃ (m : ℕ) (u : Ring) (x g : Ring⟦X⟧) (L₁ L₂ : Ring),
      1 ≤ m ∧ reduction u = 1 ∧
      2 * (z : LocalField) = algebraMap Ring LocalField (2^m*u) ∧
      embed v = algebraMap Ring LocalField (eval₂ (RingHom.id Ring) (2^m*u) x) ∧
      x*g = 1 ∧ IsDyadicIntegral m u (fun n => coefficient * coeff n (g^4)) L₁ ∧
      IsDyadicIntegral m u (fun n => coefficient * coeff n (g^3-g^4)) L₂ ∧
      reduction L₁ = residuePi ∧ reduction L₂ = (if m = 1 then residuePi^2 else 0) ∧
      ¬ (2 : Ring)^(m+1) ∣ 2^m*L₁ := by
  obtain ⟨m, u, hm, hu, hw⟩ := rational_disk_parameter hz hd
  obtain ⟨x, g, L₁, L₂, _, he, hg, h₁, h₂, r₁, r₂, depth⟩ := disk_integrals hm hu
  let w : Ring := 2^m*u
  have hwz : 2 * (z : LocalField) = algebraMap Ring LocalField w := by
    simpa [w, map_ofNat] using hw
  have hw2 : (2 : Ring) ∣ w :=
    (dvd_pow_self 2 (by omega : m ≠ 0)).trans (dvd_mul_right _ _)
  have hπ : embed (2-realTraceElement) =
      algebraMap Ring LocalField (algebraMap OK Ring (2-elevenRealTrace)) :=
    embed_integral (2-elevenRealTrace)
  have hv := congrArg embed h
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_ratCast] at hv
  have hp : embed 2 - embed realTraceElement = _ := (map_sub embed _ _).symm.trans hπ
  rw [map_ofNat] at hp
  rw [hwz, hp] at hv
  have hcurve : (embed v)^5 = algebraMap Ring LocalField
      (1 + algebraMap OK Ring (2-elevenRealTrace) * (w+w^2)) := by
    simp only [map_add, map_mul, map_pow, map_one]
    linear_combination -hv
  exact ⟨m, u, x, g, L₁, L₂, hm, hu, hwz, (value_eq_of_disk_equation he hw2 hcurve).symm,
    hg, h₁, h₂, r₁, r₂, depth⟩

end Proofs.Beal.ElevenDyadicCompletion
