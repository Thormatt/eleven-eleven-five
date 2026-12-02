module

public import Proofs.Beal.ElevenSelmerSignature
import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.FinCases

/-! # Square-class representatives from height-one valuations in a principal Dedekind domain -/

@[expose] public section

namespace Proofs.Beal.ElevenSelmerUnits

open IsDedekindDomain
open scoped nonZeroDivisors WithZero

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Additive order, positive at a zero and negative at a pole. -/
noncomputable def ord (v : HeightOneSpectrum R) (x : Kˣ) : ℤ :=
  -(v.valuationOfNeZero x).toAdd

@[simp] theorem ord_one (v : HeightOneSpectrum R) : ord v (1 : Kˣ) = 0 := by simp [ord]

@[simp] theorem ord_mul (v : HeightOneSpectrum R) (x y : Kˣ) :
    ord v (x * y) = ord v x + ord v y := by simp [ord, add_comm]

@[simp] theorem ord_div (v : HeightOneSpectrum R) (x y : Kˣ) :
    ord v (x / y) = ord v x - ord v y := by simp [ord, sub_eq_add_neg, add_comm]

@[simp] theorem ord_zpow (v : HeightOneSpectrum R) (x : Kˣ) (n : ℤ) :
    ord v (x ^ n) = ord v x * n := by simp [ord, mul_comm]

@[simp] theorem ord_pow (v : HeightOneSpectrum R) (x : Kˣ) (n : ℕ) :
    ord v (x ^ n) = ord v x * n := by simp [ord, mul_comm]

/-- A fraction has only finitely many zeros and poles. -/
theorem finite_support (x : Kˣ) : {v : HeightOneSpectrum R | ord v x ≠ 0}.Finite := by
  let nd := IsLocalization.sec R⁰ (x : K)
  have hn : nd.1 ≠ 0 := IsLocalization.sec_fst_ne_zero x.ne_zero
  apply Filter.eventually_cofinite.mp
  filter_upwards [Associates.finite_factors (I := Ideal.span {nd.1}) (by simpa using hn),
    Associates.finite_factors (I := Ideal.span {(nd.2 : R)}) (by simp)] with v hvn hvd
  change -(-((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {nd.1})).factors : ℤ) -
    -((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(nd.2 : R)})).factors : ℤ)) = 0
  rw [hvn, hvd]
  decide

private theorem valuation_one_of_ord_zero {v : HeightOneSpectrum R} {x : Kˣ} (h : ord v x = 0) :
    v.valuation K (x : K) = 1 := by
  have h' : v.valuationOfNeZero x = 1 := Multiplicative.toAdd.injective (by simpa [ord] using h)
  rw [← v.valuationOfNeZero_eq x, h', WithZero.coe_one]

/-- A fraction with trivial divisor comes from an actual unit of the base ring. -/
theorem is_unit_of_ord_zero (x : Kˣ) (h : ∀ v : HeightOneSpectrum R, ord v x = 0) :
    ∃ u : Rˣ, Units.map (algebraMap R K).toMonoidHom u = x := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) K (x : K)
    (fun v => (valuation_one_of_ord_zero (h v)).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) K (↑x⁻¹ : K)
    (fun v => (valuation_one_of_ord_zero (x := x⁻¹) (by simpa [ord] using h v)).le)
  have hab : a * b = 1 := IsFractionRing.injective R K (by simp [map_mul, ha, hb])
  exact ⟨⟨a, b, hab, mul_comm b a ▸ hab⟩, Units.ext ha⟩

variable [IsPrincipalIdealRing R]

omit [IsDedekindDomain R] in
theorem generator_ne_zero (v : HeightOneSpectrum R) :
    Submodule.IsPrincipal.generator v.asIdeal ≠ 0 :=
  mt (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mpr v.ne_bot

/-- A generator of a height-one prime ideal, viewed as a nonzero field element. -/
noncomputable def primeGenerator (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) : Kˣ :=
  Units.mk0 (algebraMap R K (Submodule.IsPrincipal.generator v.asIdeal))
    (fun h => generator_ne_zero v ((IsFractionRing.injective R K) (h.trans (map_zero _).symm)))

@[simp] theorem ord_primeGenerator (v w : HeightOneSpectrum R) [DecidableEq (HeightOneSpectrum R)] :
    ord v (primeGenerator K w) = if w = v then 1 else 0 := by
  split_ifs with h
  · subst w
    have he : v.valuationOfNeZero (primeGenerator K v) = Multiplicative.ofAdd (-1 : ℤ) := by
      apply WithZero.coe_inj.mp
      rw [v.valuationOfNeZero_eq]
      exact (v.valuation_of_algebraMap (K := K) _).trans (v.intValuation_singleton (generator_ne_zero v)
        v.asIdeal.span_singleton_generator.symm)
    simp [ord, he]
  · have hm : Submodule.IsPrincipal.generator w.asIdeal ∉ v.asIdeal := by
      intro hm
      apply h
      apply HeightOneSpectrum.ext
      exact w.isMaximal.eq_of_le v.isPrime.ne_top
        (by simpa only [← Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_generator] using hm)
    have he : v.valuationOfNeZero (primeGenerator K w) = 1 := by
      apply WithZero.coe_inj.mp
      rw [v.valuationOfNeZero_eq, WithZero.coe_one]
      exact (v.valuation_eq_one_iff_notMem (K := K)).mpr hm
    simp [ord, he]

private theorem ord_primeProduct [DecidableEq (HeightOneSpectrum R)] (v : HeightOneSpectrum R)
    (t : Finset (HeightOneSpectrum R)) (f : HeightOneSpectrum R → ℤ) :
    ord v (∏ w ∈ t, (primeGenerator K w) ^ f w) = if v ∈ t then f v else 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hav : a = v
    · subst a
      simp [ha, ih]
    · simp [ha, ih, hav, Ne.symm hav]

/-- If the orders away from `S` are even, the square class has a representative given by
an actual ring unit times distinct generators of prime ideals in `S`. -/
theorem representative_of_even_orders (S : Finset (HeightOneSpectrum R)) (x : Kˣ)
    (h : ∀ v ∉ S, 2 ∣ ord v x) :
    ∃ (u : Rˣ) (A : Finset (HeightOneSpectrum R)) (y : Kˣ), A ⊆ S ∧
      x = Units.map (algebraMap R K).toMonoidHom u * (∏ v ∈ A, primeGenerator K v) * y ^ 2 := by
  classical
  let T := (finite_support (R := R) x).toFinset
  let A := S.filter fun v => ord v x % 2 = 1
  let P := ∏ v ∈ A, primeGenerator K v
  let y := ∏ v ∈ T, (primeGenerator K v) ^ (ord v x / 2)
  have hA (v : HeightOneSpectrum R) : v ∈ A ↔ ord v x % 2 = 1 := by
    refine ⟨fun hv => (Finset.mem_filter.mp hv).2, fun hv => Finset.mem_filter.mpr ⟨?_, hv⟩⟩
    by_contra hvs
    have hd := h v hvs
    omega
  have hP (v : HeightOneSpectrum R) : ord v P = if v ∈ A then 1 else 0 := by
    simpa [P] using ord_primeProduct (K := K) v A (fun _ => 1)
  have hy (v : HeightOneSpectrum R) : ord v y = ord v x / 2 := by
    rw [show ord v y = _ from ord_primeProduct v T (fun w => ord w x / 2)]
    split_ifs with hv
    · rfl
    · have hz : ord v x = 0 := by simpa [T] using hv
      simp [hz]
  have hz (v : HeightOneSpectrum R) : ord v (x / (P * y ^ 2)) = 0 := by
    rw [ord_div, ord_mul, ord_pow, hP, hy]
    split_ifs with hv
    · have he := (hA v).mp hv
      omega
    · have he := mt (hA v).mpr hv
      omega
  obtain ⟨u, hu⟩ := is_unit_of_ord_zero _ hz
  exact ⟨u, A, y, Finset.filter_subset _ _, by change x = _ * P * y ^ 2; rw [hu, mul_assoc, div_mul_cancel]⟩

omit [IsPrincipalIdealRing R] in
/-- The normalized additive order reduces to Mathlib's multiplicative valuation on square classes
with the opposite sign. In particular their zero conditions agree. -/
theorem even_orders_of_selmer (S : Finset (HeightOneSpectrum R)) (x : Kˣ)
    (hx : QuotientGroup.mk x ∈ selmerGroup (R := R) (K := K) (S := (S : Set _)) (n := 2)) :
    ∀ v ∉ S, 2 ∣ ord v x := by
  intro v hv
  have h := hx v hv
  have hcast : ((v.valuationOfNeZero x).toAdd : ZMod 2) = 0 := by
    exact congrArg Multiplicative.toAdd h
  simpa [ord] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

/-- Every member of Mathlib's `K(S,2)` admits the supported square-class representative above. -/
theorem representative_of_selmer (S : Finset (HeightOneSpectrum R)) (x : Kˣ)
    (hx : QuotientGroup.mk x ∈ selmerGroup (R := R) (K := K) (S := (S : Set _)) (n := 2)) :
    ∃ (u : Rˣ) (A : Finset (HeightOneSpectrum R)) (y : Kˣ), A ⊆ S ∧
      x = Units.map (algebraMap R K).toMonoidHom u * (∏ v ∈ A, primeGenerator K v) * y ^ 2 :=
  representative_of_even_orders S x (even_orders_of_selmer S x hx)

/-- The chosen generators can be replaced by any supplied integral generators on `S`. The
resulting unit absorbs the change of generators. This version uses an ordinary field equality. -/
theorem representative_with_generators (S : Finset (HeightOneSpectrum R)) (x : Kˣ)
    (hx : QuotientGroup.mk x ∈ selmerGroup (R := R) (K := K) (S := (S : Set _)) (n := 2))
    (g : HeightOneSpectrum R → R) (hg : ∀ v ∈ S, Ideal.span {g v} = v.asIdeal) :
    ∃ (u : Rˣ) (A : Finset (HeightOneSpectrum R)) (y : Kˣ), A ⊆ S ∧
      (x : K) = algebraMap R K (u : R) * (∏ v ∈ A, algebraMap R K (g v)) * (y : K) ^ 2 := by
  obtain ⟨u, A, y, hA, he⟩ := representative_of_selmer S x hx
  let gen (v : HeightOneSpectrum R) := Submodule.IsPrincipal.generator v.asIdeal
  obtain ⟨e, he'⟩ := Associated.prod A g gen fun v hv => Ideal.span_singleton_eq_span_singleton.mp
    ((hg v (hA hv)).trans v.asIdeal.span_singleton_generator.symm)
  have hp : (↑(∏ v ∈ A, primeGenerator K v) : K) = algebraMap R K (∏ v ∈ A, gen v) := by
    simp [primeGenerator, gen]
  refine ⟨u * e, A, y, hA, ?_⟩
  rw [he, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hp, ← he']
  simp [mul_comm, mul_assoc]

open scoped NumberField in
/-- Number-field form with the explicit class-number hypothesis and specified prime generators. -/
theorem representative_of_class_number_one {L : Type*} [Field L] [NumberField L]
    (hcl : NumberField.classNumber L = 1) (S : Finset (HeightOneSpectrum (𝓞 L))) (x : Lˣ)
    (hx : QuotientGroup.mk x ∈ selmerGroup (R := 𝓞 L) (K := L) (S := (S : Set _)) (n := 2))
    (g : HeightOneSpectrum (𝓞 L) → 𝓞 L) (hg : ∀ v ∈ S, Ideal.span {g v} = v.asIdeal) :
    ∃ (u : (𝓞 L)ˣ) (A : Finset (HeightOneSpectrum (𝓞 L))) (y : Lˣ), A ⊆ S ∧
      (x : L) = algebraMap (𝓞 L) L (u : 𝓞 L) * (∏ v ∈ A, algebraMap (𝓞 L) L (g v)) * (y : L) ^ 2 := by
  let _ := NumberField.classNumber_eq_one_iff.mp hcl
  exact representative_with_generators S x hx g hg

open NumberField
open scoped NumberField

variable {L : Type*} [Field L] [NumberField L]

/-- Fraction-field square classes. -/
abbrev SquareClass (L : Type*) [Field L] := Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range

local instance (L : Type*) [Field L] : CommGroup (SquareClass L) :=
  QuotientGroup.Quotient.commGroup _

/-- The quotient map from nonzero field elements to square classes. -/
noncomputable def squareClass (L : Type*) [Field L] : Lˣ →* SquareClass L := QuotientGroup.mk' _

/-- The group of square classes of even order away from `S`. -/
abbrev Supported (S : Finset (HeightOneSpectrum (𝓞 L))) :=
  selmerGroup (R := 𝓞 L) (K := L) (S := (S : Set _)) (n := 2)

omit [NumberField L] in
private theorem square_class_sq (x : Lˣ) : squareClass L (x ^ 2) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩

omit [NumberField L] in
private theorem class_sq (q : SquareClass L) : q ^ 2 = 1 := by
  obtain ⟨x, rfl⟩ := (QuotientGroup.mk'_surjective _) q
  exact (map_pow (squareClass L) x 2).symm.trans (square_class_sq x)

omit [NumberField L] in
/-- Integer exponents in a square class may be replaced by their parity. -/
private theorem reduce_exponent (q : SquareClass L) (n : ℤ) : q ^ n = q ^ (n : ZMod 2).val := by
  have hn : n = ((n : ZMod 2).val : ℤ) + 2 * (n / 2) := by rw [ZMod.val_intCast]; omega
  calc
    q ^ n = q ^ (((n : ZMod 2).val : ℤ) + 2 * (n / 2)) := congrArg _ hn
    _ = _ := by rw [zpow_add, zpow_mul q 2 (n / 2)]; simp only [zpow_natCast, zpow_ofNat, class_sq, one_zpow, mul_one]

/-- A square class in `K(S,2)` is specified by at most one bit for a root of unity,
one per fundamental unit, and one per prime in `S`. -/
theorem cardinal_bound (hcl : classNumber L = 1) (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Finite (Supported S) ∧ Nat.card (Supported S) ≤ 2 ^ (1 + Units.rank L + S.card) := by
  classical
  let _ := NumberField.classNumber_eq_one_iff.mp hcl
  let U := (𝓞 L)ˣ
  let C : U →* SquareClass L := (squareClass L).comp (Units.map (algebraMap (𝓞 L) L).toMonoidHom)
  obtain ⟨ζ, hζ⟩ := exists_zpow_surjective (Units.torsion L)
  let P := (ZMod 2 × (Fin (Units.rank L) → ZMod 2)) × S.powerset
  let f (p : P) : SquareClass L :=
    (C (ζ : U)) ^ p.1.1.val * (∏ i, C (Units.fundSystem L i) ^ (p.1.2 i).val) *
      squareClass L (∏ v ∈ p.2.val, primeGenerator L v)
  have cover (q : Supported S) : ∃ p : P, f p = (q : SquareClass L) := by
    obtain ⟨x, hx⟩ := (QuotientGroup.mk'_surjective _) (q : SquareClass L)
    have hmem : squareClass L x ∈ Supported S := hx ▸ q.prop
    obtain ⟨u, A, y, hA, hu⟩ := representative_of_selmer S x hmem
    obtain ⟨⟨ω, n⟩, hω⟩ := (Units.exist_unique_eq_mul_prod L u).exists
    obtain ⟨k, hk⟩ := hζ ω
    refine ⟨⟨((k : ZMod 2), fun i => (n i : ZMod 2)), ⟨A, Finset.mem_powerset.mpr hA⟩⟩, ?_⟩
    have hC : C u = (C (ζ : U)) ^ (k : ZMod 2).val * ∏ i, C (Units.fundSystem L i) ^ (n i : ZMod 2).val := by
      change u = (ω : U) * ∏ i, Units.fundSystem L i ^ n i at hω
      rw [hω, ← hk, Subgroup.coe_zpow, map_mul, map_zpow, map_prod]
      simp only [map_zpow, reduce_exponent]
    have hh : squareClass L x = C u * squareClass L (∏ v ∈ A, primeGenerator L v) := by
      rw [hu, map_mul, square_class_sq, mul_one, map_mul]
      rfl
    exact (hh.trans (congrArg (· * _) hC)).symm.trans hx
  choose pre hpre using cover
  have inj : Function.Injective pre := fun a b hab =>
    Subtype.ext ((hpre a).symm.trans ((congrArg f hab).trans (hpre b)))
  refine ⟨Finite.of_injective pre inj, (Nat.card_le_card_of_injective pre inj).trans_eq ?_⟩
  change Nat.card ((ZMod 2 × (Fin (Units.rank L) → ZMod 2)) × ↥S.powerset) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Finset.card_powerset]
  simp [pow_add, Nat.mul_assoc]

/-- The product of a binary vector of field elements. -/
noncomputable def squareWord {n : ℕ} (a : Fin n → Lˣ) (e : Fin n → ZMod 2) : Lˣ :=
  ∏ i, a i ^ (e i).val

omit [NumberField L] in
private theorem squareWord_add {n : ℕ} (a : Fin n → Lˣ) (e f : Fin n → ZMod 2) :
    squareClass L (squareWord a (e + f)) = squareClass L (squareWord a e) * squareClass L (squareWord a f) := by
  have hb (q : SquareClass L) (i j : ZMod 2) : q ^ (i+j).val = q ^ i.val * q ^ j.val := by
    have h := class_sq q
    fin_cases i <;> fin_cases j
    · change q ^ 0 = q ^ 0 * q ^ 0; simp
    · change q ^ 1 = q ^ 0 * q ^ 1; simp
    · change q ^ 1 = q ^ 1 * q ^ 0; simp
    · change q ^ 0 = q ^ 1 * q ^ 1; simpa [sq] using h.symm
  simp only [squareWord, map_prod, map_pow, Pi.add_apply, hb, Finset.prod_mul_distrib]

omit [NumberField L] in
/-- Independence may be checked after applying any multiplicative invariant that kills squares,
such as the product of local square-class maps. -/
theorem independent_of_local_images {D : Type*} [CommGroup D] {n : ℕ}
    (a : Fin n → Lˣ) (φ : Lˣ →* D) (hφ : ∀ z : Lˣ, φ (z ^ 2) = 1)
    (hi : ∀ e : Fin n → ZMod 2, (∏ i, φ (a i) ^ (e i).val) = 1 → e = 0)
    (e : Fin n → ZMod 2) (h : ∃ z : Lˣ, squareWord a e = z ^ 2) : e = 0 := by
  obtain ⟨z, hz⟩ := h
  apply hi e
  simpa only [squareWord, map_prod, map_pow] using (congrArg φ hz).trans (hφ z)

/-- Independent supported square classes span when their number attains the cardinality bound.
Independence is expressed by a square test on actual nonzero field elements. -/
theorem spans_of_independent (hcl : classNumber L = 1) (S : Finset (HeightOneSpectrum (𝓞 L)))
    {n : ℕ} (hn : 1 + Units.rank L + S.card ≤ n) (a : Fin n → Lˣ)
    (hs : ∀ i, squareClass L (a i) ∈ Supported S)
    (hi : ∀ e : Fin n → ZMod 2, (∃ z : Lˣ, squareWord a e = z ^ 2) → e = 0)
    (x : Lˣ) (hx : squareClass L x ∈ Supported S) :
    ∃ (e : Fin n → ZMod 2) (y : Lˣ), x = squareWord a e * y ^ 2 := by
  classical
  obtain ⟨hfin, hc⟩ := cardinal_bound hcl S
  let F (e : Fin n → ZMod 2) : Supported S := ⟨squareClass L (squareWord a e), by
    simp only [squareWord, map_prod, map_pow]
    exact (Supported S).prod_mem (f := fun i => squareClass L (a i) ^ (e i).val)
      (fun i _ => (Supported S).pow_mem (hs i) _)⟩
  have hinj : Function.Injective F := by
    intro e f h
    have heq : squareClass L (squareWord a e) = squareClass L (squareWord a f) := congrArg Subtype.val h
    have hz : squareClass L (squareWord a (e-f)) = 1 := by
      have hmul : squareClass L (squareWord a (e-f)) * squareClass L (squareWord a f) =
          1 * squareClass L (squareWord a f) := by
        rwa [← squareWord_add, sub_add_cancel, one_mul]
      exact mul_right_cancel hmul
    obtain ⟨z,hz'⟩ := (QuotientGroup.eq_one_iff _).mp hz
    exact sub_eq_zero.mp (hi (e-f) ⟨z, hz'.symm⟩)
  have bound : Nat.card (Supported S) ≤ Nat.card (Fin n → ZMod 2) := by
    simpa [Nat.card_eq_fintype_card] using hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  obtain ⟨e,he⟩ := (hinj.bijective_of_nat_card_le bound).surjective ⟨squareClass L x, hx⟩
  have hh : squareClass L x = squareClass L (squareWord a e) := congrArg Subtype.val he.symm
  obtain ⟨y,hy⟩ := QuotientGroup.eq_iff_div_mem.mp hh
  exact ⟨e, y, div_eq_iff_eq_mul'.mp hy.symm⟩

open NumberField.InfinitePlace in
/-- For signature `(5,10)` and seven finite primes, 22 independent supported classes span. -/
theorem twenty_two_span (hcl : classNumber L = 1) (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hr : nrRealPlaces L = 5) (hc : nrComplexPlaces L = 10) (hS : S.card = 7)
    (a : Fin 22 → Lˣ) (hs : ∀ i, squareClass L (a i) ∈ Supported S)
    (hi : ∀ e : Fin 22 → ZMod 2, (∃ z : Lˣ, squareWord a e = z ^ 2) → e = 0)
    (x : Lˣ) (hx : squareClass L x ∈ Supported S) :
    ∃ (e : Fin 22 → ZMod 2) (y : Lˣ), x = squareWord a e * y ^ 2 := by
  apply spans_of_independent hcl S _ a hs hi x hx
  simp [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc, hS]

private theorem elevenSelmerRank : Units.rank ElevenSelmerField = 14 := by
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    elevenSelmer_nrRealPlaces, elevenSelmer_nrComplexPlaces]

/-- The numerical upper bound for the concrete descent field, using its proved signature. -/
theorem elevenSelmer_cardinal_bound (hcl : classNumber ElevenSelmerField = 1)
    (S : Finset (HeightOneSpectrum (𝓞 ElevenSelmerField))) (hS : S.card ≤ 7) :
    Finite (Supported S) ∧ Nat.card (Supported S) ≤ 2 ^ 22 := by
  obtain ⟨hfin, hc⟩ := cardinal_bound hcl S
  rw [elevenSelmerRank] at hc
  exact ⟨hfin, hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩

/-- Twenty-two independent local images certify spanning in the actual degree-25 field. -/
theorem elevenSelmer_spans_of_local_images (hcl : classNumber ElevenSelmerField = 1)
    (S : Finset (HeightOneSpectrum (𝓞 ElevenSelmerField))) (hS : S.card ≤ 7)
    (a : Fin 22 → ElevenSelmerFieldˣ) (hs : ∀ i, squareClass _ (a i) ∈ Supported S)
    {D : Type*} [CommGroup D] (φ : ElevenSelmerFieldˣ →* D) (hφ : ∀ z, φ (z ^ 2) = 1)
    (hi : ∀ e : Fin 22 → ZMod 2, (∏ i, φ (a i) ^ (e i).val) = 1 → e = 0)
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported S) :
    ∃ (e : Fin 22 → ZMod 2) (y : ElevenSelmerFieldˣ), x = squareWord a e * y ^ 2 := by
  apply spans_of_independent hcl S _ a hs (independent_of_local_images a φ hφ hi) x hx
  rw [elevenSelmerRank]
  omega

end Proofs.Beal.ElevenSelmerUnits
