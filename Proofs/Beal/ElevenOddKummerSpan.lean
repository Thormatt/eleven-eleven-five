module

public import Proofs.Beal.ElevenClassSupport
public import Proofs.Beal.ElevenOddClassSupport

/-! # The 22 concrete generators under an odd class number

Dirichlet's theorem contributes one parity bit for torsion and one for each
fundamental unit. A generator of each prime's class-number power contributes
one more bit. The previously certified 22 independent words attain this bound.
-/

@[expose] public section

namespace Proofs.Beal.ElevenOddKummerSpan

open IsDedekindDomain NumberField ElevenSelmerUnits ElevenCharacterTable ElevenOddClassSupport
open scoped NumberField

variable {L : Type*} [Field L]

local instance (K : Type*) [Field K] : CommGroup (SquareClass K) :=
  QuotientGroup.Quotient.commGroup _

private theorem class_pow_two (q : SquareClass L) : q ^ 2 = 1 := by
  obtain ⟨x, rfl⟩ := (QuotientGroup.mk'_surjective _) q
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩

private theorem exponent_parity (q : SquareClass L) (k : ℤ) :
    q ^ k = q ^ (k : ZMod 2).val := by
  rw [← zpow_natCast, ZMod.val_intCast]
  exact zpow_eq_zpow_emod' k (class_pow_two q)

/-- The finite-prime and ordinary-unit parity data bound the number of supported
square classes in any number field of odd class number. -/
theorem cardinal_bound_of_odd [NumberField L] (hcl : Odd (classNumber L))
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Finite (Supported S) ∧ Nat.card (Supported S) ≤ 2 ^ (1 + Units.rank L + S.card) := by
  classical
  let C : (𝓞 L)ˣ →* SquareClass L := (squareClass L).comp
    (Units.map (algebraMap (𝓞 L) L).toMonoidHom)
  obtain ⟨ζ, hζ⟩ := exists_zpow_surjective (Units.torsion L)
  let P := (ZMod 2 × (Fin (Units.rank L) → ZMod 2)) × S.powerset
  let word (p : P) : SquareClass L :=
    C ζ ^ p.1.1.val * (∏ i, C (Units.fundSystem L i) ^ (p.1.2 i).val) *
      squareClass L (∏ v ∈ p.2.val, primePowerGenerator L v)
  have cover (q : Supported S) : ∃ p : P, word p = (q : SquareClass L) := by
    obtain ⟨x, hx⟩ := (QuotientGroup.mk'_surjective _) (q : SquareClass L)
    have hmem : squareClass L x ∈ Supported S := hx ▸ q.prop
    obtain ⟨u, A, y, hA, hu⟩ := representative_of_class_number_odd hcl S x hmem
    obtain ⟨⟨ω, n⟩, hω⟩ := (Units.exist_unique_eq_mul_prod L u).exists
    obtain ⟨k, hk⟩ := hζ ω
    refine ⟨⟨((k : ZMod 2), fun i => (n i : ZMod 2)), ⟨A, Finset.mem_powerset.mpr hA⟩⟩, ?_⟩
    have hC : C u = C ζ ^ (k : ZMod 2).val *
        ∏ i, C (Units.fundSystem L i) ^ (n i : ZMod 2).val := by
      change u = (ω : (𝓞 L)ˣ) * ∏ i, Units.fundSystem L i ^ n i at hω
      rw [hω, ← hk, Subgroup.coe_zpow, map_mul, map_zpow, map_prod]
      simp only [map_zpow, exponent_parity]
    have hh : squareClass L x = C u * squareClass L (∏ v ∈ A, primePowerGenerator L v) := by
      rw [hu, map_mul, map_pow, class_pow_two, mul_one, map_mul]
      rfl
    exact (hh.trans (congrArg (· * _) hC)).symm.trans hx
  choose preimage hpreimage using cover
  have inj : Function.Injective preimage := fun a b hab =>
    Subtype.ext ((hpreimage a).symm.trans ((congrArg word hab).trans (hpreimage b)))
  refine ⟨Finite.of_injective preimage inj, (Nat.card_le_card_of_injective preimage inj).trans_eq ?_⟩
  change Nat.card ((ZMod 2 × (Fin (Units.rank L) → ZMod 2)) × ↥S.powerset) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Finset.card_powerset]
  simp [pow_add, Nat.mul_assoc]

private theorem word_add {n : ℕ} (a : Fin n → Lˣ) (e f : Fin n → ZMod 2) :
    squareClass L (squareWord a (e + f)) =
      squareClass L (squareWord a e) * squareClass L (squareWord a f) := by
  have parity (q : SquareClass L) (i j : ZMod 2) : q ^ (i + j).val = q ^ i.val * q ^ j.val := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (class_pow_two q), pow_add]
  simp only [squareWord, map_prod, map_pow, Pi.add_apply, parity, Finset.prod_mul_distrib]

/-- The 22 certified words span all square classes supported above 2, 5 and 11
provided that the class number of the degree-25 field is odd. -/
theorem classRepresentatives_span_of_odd (hcl : Odd (classNumber ElevenSelmerField))
    (x : ElevenSelmerFieldˣ) (hx : squareClass _ x ∈ Supported elevenSelmerSupport) :
    ∃ (e : Fin 22 → ZMod 2) (y : ElevenSelmerFieldˣ),
      x = squareWord classRepresentative e * y ^ 2 := by
  classical
  obtain ⟨hfin, hc⟩ := cardinal_bound_of_odd hcl elevenSelmerSupport
  let word (e : Fin 22 → ZMod 2) : Supported elevenSelmerSupport :=
    ⟨squareClass _ (squareWord classRepresentative e), by
      simp only [squareWord, map_prod, map_pow]
      exact (Supported elevenSelmerSupport).prod_mem
        (f := fun i => squareClass _ (classRepresentative i) ^ (e i).val) (fun i _ =>
        (Supported elevenSelmerSupport).pow_mem (classRepresentative_supported i) _)⟩
  have inj : Function.Injective word := by
    intro e f hef
    have heq : squareClass _ (squareWord classRepresentative e) =
        squareClass _ (squareWord classRepresentative f) := congrArg Subtype.val hef
    have hzero : squareClass _ (squareWord classRepresentative (e - f)) = 1 := by
      have hmul : squareClass _ (squareWord classRepresentative (e - f)) *
            squareClass _ (squareWord classRepresentative f) =
          1 * squareClass _ (squareWord classRepresentative f) := by
        rwa [← word_add, sub_add_cancel, one_mul]
      exact mul_right_cancel hmul
    obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp hzero
    exact sub_eq_zero.mp (classRepresentatives_independent (e - f) ⟨z, hz.symm⟩)
  have bound : Nat.card (Supported elevenSelmerSupport) ≤ Nat.card (Fin 22 → ZMod 2) := by
    simpa [Nat.card_eq_fintype_card, Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      elevenSelmer_nrRealPlaces, elevenSelmer_nrComplexPlaces, elevenSelmerSupport_card] using hc
  obtain ⟨e, he⟩ := (inj.bijective_of_nat_card_le bound).surjective ⟨squareClass _ x, hx⟩
  have hh : squareClass _ x = squareClass _ (squareWord classRepresentative e) :=
    congrArg Subtype.val he.symm
  obtain ⟨y, hy⟩ := QuotientGroup.eq_iff_div_mem.mp hh
  exact ⟨e, y, div_eq_iff_eq_mul'.mp hy.symm⟩

end Proofs.Beal.ElevenOddKummerSpan
