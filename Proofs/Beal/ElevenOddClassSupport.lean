module

public import Proofs.Beal.ElevenSelmerUnits

/-! # Supported square classes in fields of odd class number

For each finite prime we fix a generator of its class-number power. These
generators record the parity of the divisor of a field element. Raising the
element to the odd class number makes the correction principal and leaves
its square class unchanged.
-/

@[expose] public section

namespace Proofs.Beal.ElevenOddClassSupport

open NumberField IsDedekindDomain ElevenSelmerUnits
open scoped NumberField nonZeroDivisors WithZero

variable (L : Type*) [Field L] [NumberField L]
local notation "O" => 𝓞 L
local notation "Places" => HeightOneSpectrum (𝓞 L)

theorem exists_prime_power_element (v : Places) :
    ∃ a : O, Ideal.span {a} = v.asIdeal ^ classNumber L := by
  let P : (Ideal O)⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hc : ClassGroup.mk0 (P ^ classNumber L) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨⟨a, ha⟩⟩ := (ClassGroup.mk0_eq_one_iff (P ^ classNumber L).property).mp hc
  exact ⟨a, ha.symm⟩

/-- An integral generator of the class-number power of the given prime. -/
noncomputable def primePowerElement (v : Places) : O :=
  (exists_prime_power_element L v).choose

theorem span_primePowerElement (v : Places) :
    Ideal.span {primePowerElement L v} = v.asIdeal ^ classNumber L :=
  (exists_prime_power_element L v).choose_spec

theorem primePowerElement_ne_zero (v : Places) : primePowerElement L v ≠ 0 := by
  intro hz
  have hs := span_primePowerElement L v
  rw [hz, Ideal.span_singleton_zero] at hs
  exact pow_ne_zero _ v.ne_bot hs.symm

/-- The chosen prime-power generator as a nonzero field element. -/
noncomputable def primePowerGenerator (v : Places) : Lˣ :=
  Units.mk0 (algebraMap O L (primePowerElement L v))
    (fun h ↦ primePowerElement_ne_zero L v (IsFractionRing.injective O L (h.trans (map_zero _).symm)))

@[simp] theorem ord_primePowerGenerator (v w : Places) [DecidableEq Places] :
    ord v (primePowerGenerator L w) = if w = v then (classNumber L : ℤ) else 0 := by
  let m := multiplicity v.asIdeal (w.asIdeal ^ classNumber L)
  have he : v.valuationOfNeZero (primePowerGenerator L w) = Multiplicative.ofAdd (-(m : ℤ)) := by
    apply WithZero.coe_inj.mp
    rw [v.valuationOfNeZero_eq]
    change v.valuation L (algebraMap O L (primePowerElement L w)) = WithZero.exp (-(m : ℤ))
    rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity (primePowerElement_ne_zero L w),
      span_primePowerElement]
  rw [ord, he]
  change -(-(m : ℤ)) = _
  rw [neg_neg]
  by_cases hv : w = v
  · subst w
    simp [m, multiplicity_pow_self_of_prime v.prime]
  · have hnd : ¬ v.asIdeal ∣ w.asIdeal := by
      intro hd
      have ha := (v.irreducible.dvd_irreducible_iff_associated w.irreducible).mp hd
      exact hv (HeightOneSpectrum.ext (associated_iff_eq.mp ha).symm)
    simp [m, hv, multiplicity_pow v.prime, multiplicity_eq_zero_of_not_dvd hnd]

private theorem ord_primePowerProduct [DecidableEq Places] (v : Places) (T : Finset Places)
    (f : Places → ℤ) :
    ord v (∏ w ∈ T, (primePowerGenerator L w) ^ f w) =
      if v ∈ T then (classNumber L : ℤ)*f v else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert w T hw ih =>
    by_cases he : w = v
    · subst w
      simp [hw, ih]
    · simp [hw, ih, he, Ne.symm he]

variable {L}

/-- For odd class number, all supported square classes are represented by an integral unit
times a product of the fixed prime-power generators over a subset of the support. -/
theorem representative_of_class_number_odd (hcl : Odd (classNumber L))
    (S : Finset Places) (x : Lˣ) (hx : squareClass L x ∈ Supported S) :
    ∃ (u : Oˣ) (A : Finset Places) (y : Lˣ), A ⊆ S ∧
      x = Units.map (algebraMap O L).toMonoidHom u * (∏ v ∈ A, primePowerGenerator L v) * y^2 := by
  classical
  have hs := even_orders_of_selmer S x hx
  let T := (finite_support (R := O) x).toFinset
  let A := S.filter fun v ↦ ord v x % 2 = 1
  let P := ∏ v ∈ A, primePowerGenerator L v
  let Y := ∏ v ∈ T, (primePowerGenerator L v)^(ord v x / 2)
  have hA (v : Places) : v ∈ A ↔ ord v x % 2 = 1 := by
    refine ⟨fun hv ↦ (Finset.mem_filter.mp hv).2, fun hodd ↦ Finset.mem_filter.mpr ⟨?_,hodd⟩⟩
    by_contra hvs
    have := hs v hvs
    omega
  have hP (v : Places) : ord v P = if v ∈ A then (classNumber L : ℤ) else 0 := by
    simpa [P] using ord_primePowerProduct L v A (fun _ ↦ 1)
  have hY (v : Places) : ord v Y = (classNumber L : ℤ)*(ord v x / 2) := by
    change ord v (∏ w ∈ T, (primePowerGenerator L w) ^ (ord w x / 2)) = _
    rw [ord_primePowerProduct]
    split_ifs with hv
    · rfl
    · have hz : ord v x = 0 := by simpa [T] using hv
      simp [hz]
  have hz (v : Places) : ord v (x ^ classNumber L / (P * Y ^ 2)) = 0 := by
    rw [ord_div, ord_pow, ord_mul, ord_pow, hP, hY]
    split_ifs with hv
    · have hodd := (hA v).mp hv
      have he : ord v x = 2*(ord v x / 2)+1 := by omega
      linear_combination (classNumber L : ℤ)*he
    · have hev := mt (hA v).mpr hv
      have he : ord v x = 2*(ord v x / 2) := by omega
      linear_combination (classNumber L : ℤ)*he
  obtain ⟨u,hu⟩ := is_unit_of_ord_zero _ hz
  obtain ⟨k,hk⟩ := hcl
  refine ⟨u,A,Y/x^k,Finset.filter_subset _ _,?_⟩
  change x = _ * P * (Y/x^k)^2
  have he : x^(classNumber L) = Units.map (algebraMap O L).toMonoidHom u * P * Y^2 := by
    rw [hu, mul_assoc, div_mul_cancel]
  calc
    x = x^(classNumber L)/(x^k)^2 := by
      rw [hk, show 2*k+1 = k*2+1 by omega, pow_succ, pow_mul, mul_comm, mul_div_cancel_right]
    _ = _ := by rw [he, div_pow, mul_div_assoc]

end Proofs.Beal.ElevenOddClassSupport
