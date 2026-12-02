module

public import Proofs.Beal.ElevenDyadicSquares
public import Proofs.Beal.ElevenGeometricDescent
import Mathlib.Tactic.LinearCombination

/-! # The dyadic character on local square classes of the branch field

`LocalBranchField` is the branch-root field over the dyadic completion of the real
quintic field. Its subring `A = R[b]/(b⁵ - r)`, with `R` the completed integers, satisfies
the hypotheses of `ElevenDyadicSquares.Hyp`. Its fraction field is the local field. The
abstract construction therefore gives a character on local units that kills squares. After
the fixed change of coordinates, its restriction to the 22 global representatives is the
B38 matrix, by the same kernel-checked certificates as in the global case.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Proofs.Beal.ElevenDyadicLocalSquares

open NumberField Polynomial Ideal ElevenCurveLocalization ElevenDyadicSquares
  ElevenDyadicSquares.Cert ElevenCharacterTable ElevenDyadicMatrix ElevenSelmerUnits ElevenAffineRing

local notation "OK" => 𝓞 ElevenRealField
local notation "R" => ElevenDyadicCompletion.Ring
local notation "LF" => ElevenDyadicCompletion.LocalField
local notation "E" => LocalBranchField

/-- The image of `t` in the completed integers. -/
noncomputable abbrev tR : R := algebraMap OK R elevenRealTrace

/-- The unit `e` with `r = 2e`. -/
noncomputable abbrev eR : R := algebraMap OK R unitE

/-- The unit `ε = e⁻¹`. -/
noncomputable abbrev epsR : R := algebraMap OK R ((2 + elevenRealTrace) * unitE)

theorem epsR_mul_eR : epsR * eR = 1 := by
  rw [← map_mul, show (2 + elevenRealTrace) * unitE * unitE = 1 by linear_combination unitE_sq,
    map_one]

/-- The Eisenstein polynomial `X⁵ - 2e` of the uniformizer. -/
noncomputable abbrev fR : R[X] := X^5 - C (2 * eR)

theorem fR_monic : fR.Monic := monic_X_pow_sub_C _ (by norm_num)

theorem fR_natDegree : fR.natDegree = 5 := natDegree_X_pow_sub_C _

/-- The integral model `R[b]`. -/
abbrev A := AdjoinRoot fR

theorem embed_radicand :
    ElevenDyadicCompletion.embed (elevenRadicand realTraceElement) = algebraMap R LF (2 * eR) := by
  have h : elevenRadicand realTraceElement = ((2 * unitE : OK) : ElevenRealField) := by
    have ht : algebraMap OK ElevenRealField elevenRealTrace = realTraceElement := rfl
    change _ = algebraMap OK ElevenRealField (2 * unitE)
    simp only [unitE, elevenRadicand, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
      map_one, ht]
    ring
  rw [h, ElevenDyadicCompletion.embed_integral, map_mul, map_ofNat]

theorem embed_two_sub :
    ElevenDyadicCompletion.embed (2 - realTraceElement) = algebraMap R LF (2 - tR) := by
  have h : (2 - realTraceElement : ElevenRealField) = ((2 - elevenRealTrace : OK) : ElevenRealField) := by
    change _ = algebraMap OK ElevenRealField (2 - elevenRealTrace)
    rw [map_sub, map_ofNat]
    rfl
  rw [h, ElevenDyadicCompletion.embed_integral, map_sub, map_ofNat]

theorem algebraMap_R_E (x : R) : algebraMap R E x = algebraMap LF E (algebraMap R LF x) :=
  IsScalarTower.algebraMap_apply R LF E x

theorem localGenerator_pow' : localGenerator^5 = algebraMap R E (2 * eR) := by
  rw [localGenerator_pow, embed_radicand, algebraMap_R_E]

theorem localGenerator_sq_root :
    localGenerator^2 * AdjoinRoot.root (branchPolynomial (ElevenDyadicCompletion.embed elevenCurveConstant)) =
      algebraMap R E (2 - tR) := by
  rw [localGenerator_sq_mul_root, embed_two_sub, algebraMap_R_E]

/-- The embedding of the integral model into the local branch field. -/
noncomputable def phi : A →+* E :=
  AdjoinRoot.lift (algebraMap R E) localGenerator (by
    simp [fR, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, localGenerator_pow'])

@[simp] theorem phi_root : phi (AdjoinRoot.root fR) = localGenerator := AdjoinRoot.lift_root _

@[simp] theorem phi_of (x : R) : phi (AdjoinRoot.of fR x) = algebraMap R E x := AdjoinRoot.lift_of _

theorem fR_irreducible_LF : Irreducible (fR.map (algebraMap R LF)) := by
  have hprime : (span {(2 : R)}).IsPrime :=
    (inferInstance : ElevenDyadicCompletion.maximal.IsMaximal).isPrime
  have heis : fR.IsEisensteinAt (span {(2 : R)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [fR_monic.leadingCoeff]
      exact hprime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr
    · intro n hn
      rw [fR_natDegree] at hn
      simp only [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [Ideal.mem_span_singleton]
    · simp only [coeff_sub, coeff_X_pow, coeff_C, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      simp only [show (0 : ℕ) ≠ 5 by norm_num, ite_false, ite_true, zero_sub]
      rintro ⟨w, hw⟩
      have h2 : (2 : R) ≠ 0 := two_ne_zero
      have he : eR = -(2 * w) := by
        apply mul_left_cancel₀ h2
        linear_combination -hw
      have hu : ElevenDyadicCompletion.reduction eR ≠ 0 := by
        intro h0
        have := congrArg ElevenDyadicCompletion.reduction epsR_mul_eR
        rw [map_mul, h0, mul_zero, map_one] at this
        exact zero_ne_one this
      apply hu
      rw [he, map_neg, map_mul, map_ofNat, show (2 : ElevenGoodReduction.ResidueField) = 0 from
        CharP.cast_eq_zero _ 2, zero_mul, neg_zero]
  have hirr := heis.irreducible hprime fR_monic.isPrimitive (by rw [fR_natDegree]; norm_num)
  exact (fR_monic.irreducible_iff_irreducible_map_fraction_map).mp hirr

theorem phi_injective : Function.Injective phi := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    have hq : AdjoinRoot.mk fR p = AdjoinRoot.mk fR (p %ₘ fR) := by
      apply AdjoinRoot.mk_eq_mk.mpr
      exact ⟨p /ₘ fR, by linear_combination -(modByMonic_add_div p fR)⟩
    rw [hq] at hx ⊢
    set q := p %ₘ fR
    have hdeg : q.degree < 5 := by
      have := degree_modByMonic_lt p fR_monic
      rwa [degree_eq_natDegree fR_monic.ne_zero, fR_natDegree] at this
    have hev : aeval localGenerator (q.map (algebraMap R LF)) = 0 := by
      rw [aeval_map_algebraMap]
      simpa [phi, AdjoinRoot.lift_mk, aeval_def] using hx
    have hmin : fR.map (algebraMap R LF) = minpoly LF localGenerator := by
      apply minpoly.eq_of_irreducible_of_monic fR_irreducible_LF
      · rw [aeval_map_algebraMap, aeval_def]
        simp [fR, localGenerator_pow']
      · exact fR_monic.map _
    by_contra hne
    have hq0 : q ≠ 0 := by
      rintro h0
      exact hne (by rw [h0, map_zero])
    have hqm : q.map (algebraMap R LF) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective R LF)).mpr hq0
    have := minpoly.degree_le_of_ne_zero LF localGenerator hqm hev
    rw [← hmin, degree_map_eq_of_injective (IsFractionRing.injective R LF),
      degree_map_eq_of_injective (IsFractionRing.injective R LF),
      degree_eq_natDegree fR_monic.ne_zero, fR_natDegree] at this
    exact absurd (lt_of_le_of_lt this hdeg) (lt_irrefl _)

instance : IsDomain A := phi_injective.isDomain phi

theorem localGenerator_ne_zero : localGenerator ≠ 0 := by
  intro h
  have h5 := localGenerator_pow'
  rw [h, zero_pow (by norm_num)] at h5
  have hinj : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R LF E]
    exact (algebraMap LF E).injective.comp (IsFractionRing.injective R LF)
  have : (2 * eR : R) = 0 := hinj (h5.symm.trans (map_zero _).symm)
  have hu := epsR_mul_eR
  have h2 : (2 : R) = 2 * (eR * epsR) := by rw [mul_comm eR, hu, mul_one]
  rw [← mul_assoc, this, zero_mul] at h2
  exact two_ne_zero h2

theorem algebraMap_R_E_injective : Function.Injective (algebraMap R E) := by
  rw [IsScalarTower.algebraMap_eq R LF E]
  exact (algebraMap LF E).injective.comp (IsFractionRing.injective R LF)

/-- `A` is an algebra over itself inside the local field. -/
noncomputable instance algAE : Algebra A E := phi.toAlgebra

theorem algebraMap_A_E (x : A) : algebraMap A E x = phi x := rfl

instance : IsFractionRing A E := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    apply isUnit_iff_ne_zero.mpr
    rw [algebraMap_A_E]
    exact fun h ↦ nonZeroDivisors.coe_ne_zero y (phi_injective (h.trans (map_zero _).symm))
  · intro z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    obtain ⟨s, hs, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    set P := IsLocalization.integerNormalization (nonZeroDivisors R) p
    set N := P.natDegree
    set θ := AdjoinRoot.root (branchPolynomial (ElevenDyadicCompletion.embed elevenCurveConstant))
    let a : A := ∑ i ∈ Finset.range (N+1),
      AdjoinRoot.of fR (P.coeff i * (2 - tR)^i) * AdjoinRoot.root fR ^ (2*(N-i))
    let c : A := AdjoinRoot.of fR s * AdjoinRoot.root fR ^ (2*N)
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have hphic : phi c = algebraMap R E s * localGenerator^(2*N) := by
      simp [c, map_mul, map_pow]
    have hc : c ∈ nonZeroDivisors A := by
      apply mem_nonZeroDivisors_of_ne_zero
      intro h0
      have := congrArg phi h0
      rw [hphic, map_zero] at this
      rcases mul_eq_zero.mp this with h | h
      · exact hs0 (algebraMap_R_E_injective (h.trans (map_zero _).symm))
      · exact pow_ne_zero _ localGenerator_ne_zero h
    refine ⟨(a, ⟨c, hc⟩), ?_⟩
    simp only [algebraMap_A_E]
    rw [hphic]
    have h1 : AdjoinRoot.mk _ p * algebraMap R E s = aeval θ P := by
      have hsp : s • p = C (algebraMap R LF s) * p := by
        rw [Algebra.smul_def]
        rfl
      rw [algebraMap_R_E, AdjoinRoot.algebraMap_eq, AdjoinRoot.of, RingHom.comp_apply,
        ← map_mul, mul_comm, ← hsp, ← hP, ← AdjoinRoot.aeval_eq, aeval_map_algebraMap]
    rw [← mul_assoc, h1, aeval_eq_sum_range, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : localGenerator^(2*N) = (localGenerator^2)^i * localGenerator^(2*(N-i)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow, map_mul, map_pow, phi_root, phi_of, map_mul, map_pow, Algebra.smul_def,
      ← localGenerator_sq_root]
    ring
  · intro x y h
    exact ⟨1, by rw [phi_injective h]⟩

/-! ### The residue map of the integral model -/

/-- Reduction `A → F₃₂`, sending `b` to zero. -/
noncomputable def psi : A →+* ElevenGoodReduction.ResidueField :=
  AdjoinRoot.lift ElevenDyadicCompletion.reduction 0 (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, map_ofNat,
      show (2 : ElevenGoodReduction.ResidueField) = 0 from CharP.cast_eq_zero _ 2]
    ring)

theorem psi_surjective : Function.Surjective psi := by
  intro z
  obtain ⟨x, rfl⟩ := ElevenDyadicCompletion.reduction_surjective z
  exact ⟨AdjoinRoot.of fR x, AdjoinRoot.lift_of _⟩

theorem root_pow_five : AdjoinRoot.root fR ^ 5 = AdjoinRoot.of fR (2 * eR) := by
  have h := AdjoinRoot.eval₂_root fR
  simp only [fR, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  linear_combination h

theorem two_eq_A : (2 : A) = AdjoinRoot.root fR ^ 5 * AdjoinRoot.of fR epsR := by
  rw [root_pow_five, ← map_mul, show 2 * eR * epsR = 2 by
    linear_combination 2 * epsR_mul_eR, map_ofNat]

theorem ker_psi : RingHom.ker psi = span {AdjoinRoot.root fR} := by
  apply le_antisymm
  · intro x hx
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      have hp := X_mul_divX_add p
      have hred : ElevenDyadicCompletion.reduction (p.coeff 0) = 0 := by
        have h0 : psi (AdjoinRoot.mk fR p) = 0 := hx
        rw [← hp, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
        simpa [psi] using h0
      have hmem : p.coeff 0 ∈ RingHom.ker ElevenDyadicCompletion.reduction := hred
      rw [ElevenDyadicCompletion.ker_reduction, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      rw [← hp, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, hw, map_mul, map_ofNat,
        two_eq_A, Ideal.mem_span_singleton]
      exact ⟨AdjoinRoot.mk fR p.divX + AdjoinRoot.root fR ^ 4 * AdjoinRoot.of fR epsR *
        AdjoinRoot.of fR w, by ring⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact AdjoinRoot.lift_root _

theorem span_root_isMaximal : (span {AdjoinRoot.root fR}).IsMaximal :=
  ker_psi ▸ RingHom.ker_isMaximal_of_surjective psi psi_surjective

theorem span_root_card : Nat.card (A ⧸ span {AdjoinRoot.root fR}) = 32 := by
  have e := (Ideal.quotEquivOfEq ker_psi).symm.trans
    (RingHom.quotientKerEquivOfSurjective psi_surjective)
  rw [Nat.card_congr e.toEquiv, ElevenGoodReduction.residueField_card]

theorem root_ne_zero : AdjoinRoot.root fR ≠ 0 := by
  intro h
  have := congrArg phi h
  rw [phi_root, map_zero] at this
  exact localGenerator_ne_zero this

/-- The integral model satisfies the hypotheses of the abstract construction. -/
theorem hypA : Hyp (AdjoinRoot.root fR) (AdjoinRoot.of fR tR) (AdjoinRoot.of fR epsR) where
  prime := (Ideal.span_singleton_prime root_ne_zero).mp span_root_isMaximal.isPrime
  maximal := span_root_isMaximal
  two_eq := two_eq_A
  eps := by
    intro h
    have hu : IsUnit (AdjoinRoot.of fR epsR) := IsUnit.of_mul_eq_one (AdjoinRoot.of fR eR) (by
      rw [← map_mul, epsR_mul_eR, map_one])
    exact ((Ideal.span_singleton_prime root_ne_zero).mp span_root_isMaximal.isPrime).not_isUnit
      (isUnit_of_dvd_unit h hu)
  trace := by
    have := congrArg (fun x ↦ AdjoinRoot.of fR (algebraMap OK R x)) elevenRealTrace_eq_zero
    simpa [elevenTracePolynomial, map_ofNat] using this
  card := span_root_card

theorem root_pow_five_rad : AdjoinRoot.root fR ^ 5 = evT (AdjoinRoot.of fR tR) rad := by
  rw [root_pow_five]
  simp only [evT, rad, eR, unitE, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
    map_one, Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
  ring

/-! ### The local character -/

instance : IsNoetherianRing A := inferInstance

instance : WfDvdMonoid A := inferInstance

/-- The dyadic character on units of the local branch field (filtration coordinates). -/
noncomputable def localChi : Eˣ →* Multiplicative (Fin 27 → ZMod 2) := chi hypA E

/-- The character on local square classes, in the coordinates of `ElevenDyadicMatrix`. -/
noncomputable def localCharacter : SquareClass E →* Multiplicative (Fin 27 → ZMod 2) :=
  changeHom.comp (QuotientGroup.lift (powMonoidHom 2 : Eˣ →* Eˣ).range localChi (by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    exact chi_sq hypA u))

@[simp] theorem localCharacter_mk (u : Eˣ) :
    localCharacter (squareClass E u) = changeHom (localChi u) := rfl

theorem coord_of_checkCert_A {a : List (List ℤ)} {n Eb : ℕ} {σ τ : List (List ℤ)}
    (h : checkCert a n Eb σ τ = true) :
    IsCoord (AdjoinRoot.root fR) (AdjoinRoot.of fR tR)
      (evB (AdjoinRoot.of fR tR) (AdjoinRoot.root fR) a) n (eBits Eb) (fBit Eb) := by
  obtain ⟨h1, h2⟩ := checkCert_sound hypA.two_eq hypA.trace root_pow_five_rad h
  refine coord_of_cert hypA (σ := evB (AdjoinRoot.of fR tR) (AdjoinRoot.root fR) σ) ?_ h1
  intro hb
  exact ndvd_of_dvd_sub_one hypA h2 (dvd_mul_of_dvd_left hb _)

theorem evT_ringHom {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (t : S) (p : List ℤ) :
    f (evT t p) = evT (f t) p := by
  induction p with
  | nil => simp [evT]
  | cons a as ih => simp [evT, ih]

theorem evB_ringHom {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (t b : S)
    (X : List (List ℤ)) : f (evB t b X) = evB (f t) (f b) X := by
  induction X with
  | nil => simp [evB]
  | cons p ps ih => simp [evB, ih, evT_ringHom]

/-- **The 22 column identities for the local character**, in the form used by
`ElevenGeometricDescent` (B57) and `ElevenHalvingDescent`. -/
theorem localCharacter_columns (j : Fin 22) :
    (ElevenGeometricDescent.restrictedCharacters localCharacter (classRepresentative j)).toAdd =
      fun i ↦ localization i j := by
  set a : A := evB (AdjoinRoot.of fR tR) (AdjoinRoot.root fR)
    (characterCoefficients[j].map fun c ↦ [c])
  have hc := coord_of_checkCert_A (repCerts_ok j)
  have hval : phi a = restrictSelmer ElevenDyadicCompletion.embed (classRepresentative j : ElevenSelmerField) := by
    have h2 : (classRepresentative j : ElevenSelmerField) =
        evB 0 elevenSelmerGenerator (characterCoefficients[j].map fun c ↦ [c]) := by
      rw [classRepresentative_evaluates, characterPolynomial]
      rw [evB_coeffs_gen]
      congr 1
    rw [h2, evB_ringHom, evB_coeffs_gen, evB_ringHom, phi_root, evB_coeffs_gen]
    rfl
  set u := Units.map (restrictSelmer ElevenDyadicCompletion.embed).toMonoidHom (classRepresentative j)
  have hK : algebraMap A E a ≠ 0 := by
    rw [algebraMap_A_E, hval]
    exact u.ne_zero
  have ha : a ≠ 0 := fun h ↦ hK (by rw [h, map_zero])
  have hu : u = Units.mk0 (algebraMap A E a) hK := by
    ext
    rw [Units.val_mk0, algebraMap_A_E, hval]
    rfl
  change (changeHom (localChi u)).toAdd = _
  rw [hu, localChi, chi_algebraMap hypA ha hK, chiA_spec hypA ha hc, changeHom_toAdd]
  exact columns_check j

/-- Local units congruent to the disk representatives modulo `b¹¹` have the two targets. -/
theorem localCharacter_disk (j : Fin 2) (a : A) (ha : a ≠ 0)
    (hcong : AdjoinRoot.root fR ^ 11 ∣
      a - evB (AdjoinRoot.of fR tR) (AdjoinRoot.root fR) diskCerts[j].1) :
    (localCharacter (squareClass E (Units.mk0 (algebraMap A E a)
      (fun h ↦ ha (phi_injective (h.trans (map_zero _).symm)))))).toAdd = ![targetA, targetB] j := by
  have hc := coord_congr hypA (coord_of_checkCert_A (diskCerts_ok j)) hcong
  rw [localCharacter_mk, localChi, chi_algebraMap hypA ha, chiA_spec hypA ha hc]
  exact disk_columns_check j

/-- **Square criterion (finite form).** A local unit with trivial character is, up to
`c²` and an even power of `b`, a unit that is a square modulo every power of `b`. -/
theorem localCharacter_eq_zero_sq (x : Eˣ) (h : (localCharacter (squareClass E x)).toAdd = 0)
    (N : ℕ) : ∃ (c y ρ : A) (m : ℕ), c ≠ 0 ∧ ¬ AdjoinRoot.root fR ∣ y ∧
      (x : E) * (algebraMap A E c)^2 = algebraMap A E (AdjoinRoot.root fR ^ (2*m) * y) ∧
        AdjoinRoot.root fR ^ N ∣ y - ρ^2 := by
  have h0 : localChi x = 1 := by
    rw [localCharacter_mk, changeHom_toAdd] at h
    exact Multiplicative.toAdd.injective (changeMatrix_injective h)
  exact chi_eq_one_sq hypA x h0 N

/-- The chart label `A = 25(1-b²)² - 10πb²(1-b²)` in the local integral model. -/
noncomputable def chartAloc : A :=
  25*(1-AdjoinRoot.root fR^2)^2 - 10*(2-AdjoinRoot.of fR tR)*AdjoinRoot.root fR^2*(1-AdjoinRoot.root fR^2)

/-- The chart label `B = A + 2π²b⁴` in the local integral model. -/
noncomputable def chartBloc : A := chartAloc + 2*(2-AdjoinRoot.of fR tR)^2*AdjoinRoot.root fR^4

theorem phi_chartAloc : phi chartAloc = 25*(1-localGenerator^2)^2 -
    10*algebraMap R E (2 - tR)*localGenerator^2*(1-localGenerator^2) := by
  simp [chartAloc, map_sub, map_mul, map_pow, map_ofNat]

theorem phi_chartBloc : phi chartBloc = phi chartAloc + 2*(algebraMap R E (2 - tR))^2*localGenerator^4 := by
  simp [chartBloc, map_sub, map_mul, map_pow, map_ofNat]

theorem chart_coord_loc (j : Fin 2) :
    IsCoord (AdjoinRoot.root fR) (AdjoinRoot.of fR tR) (![chartAloc, chartBloc] j) 0
      (eBits chartCerts[j].1) (fBit chartCerts[j].1) := by
  have hc := coord_of_checkCert_A (chartCerts_ok j)
  fin_cases j
  · simpa [(evB_chart A _ _).1, chartAloc] using hc
  · simpa [(evB_chart A _ _).2, chartAloc, chartBloc] using hc

/-- **The exact chart labels have the two target vectors under the local character.** -/
theorem localCharacter_chart (j : Fin 2) :
    (localCharacter (squareClass E (Units.mk0 (algebraMap A E (![chartAloc, chartBloc] j))
      (fun h ↦ (chart_coord_loc j).ne_zero hypA
        (phi_injective (h.trans (map_zero _).symm)))))).toAdd = ![targetA, targetB] j := by
  have hc := chart_coord_loc j
  rw [localCharacter_mk, localChi, chi_algebraMap hypA (hc.ne_zero hypA),
    chiA_spec hypA (hc.ne_zero hypA) hc]
  exact chart_columns_check j

end Proofs.Beal.ElevenDyadicLocalSquares
