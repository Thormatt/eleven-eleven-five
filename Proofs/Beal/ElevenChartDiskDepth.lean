module

public import Proofs.Beal.ElevenDyadicCompletion
public import Proofs.Beal.ElevenHalvingDescent

/-! # Coordinates of rational points in the dyadic halving chart -/

@[expose] public section

namespace Proofs.Beal.ElevenChartDiskDepth

open NumberField ElevenGoodReduction ElevenDyadicCompletion ElevenChartHalving

local notation "O" => ElevenDyadicCompletion.Ring
local notation "K" => ElevenDyadicCompletion.LocalField
local notation "ρ" => ElevenDyadicCompletion.reduction
local notation "ι" => algebraMap O K

/-- The first coordinate at a disk point has the same first nonzero digit as 2^m·c. -/
theorem abscissa_congruence (m : ℕ) (hm : 1 ≤ m) (t x : O) (ht : ρ t = 1)
    (h : 5 * coefficient * (2^m*t) * (2^m*t+1) = x^5-1) :
    (2 : O)^(m+1) ∣ (x-1) - 2^m*coefficient := by
  have h2 : (2 : ResidueField) = 0 := CharP.cast_eq_zero _ 2
  have h5 : (5 : ResidueField) = 1 := by linear_combination 2 * h2
  have hx : ρ x = 1 := by
    apply fifth_root_one_residue_32 (by rw [← Nat.card_eq_fintype_card, residueField_card])
    have he := congrArg ρ h
    simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, h2,
      zero_pow (by omega : m ≠ 0), zero_mul, mul_zero] at he
    linear_combination -he
  let g := x^4+x^3+x^2+x+1
  have hg : ρ g = 1 := by simp [g,hx]; linear_combination 2 * h2
  have hgU := (isUnit_iff_residue_ne_zero g).mpr (hg ▸ one_ne_zero)
  let v := hgU.unit
  have hv : (v : O) = g := hgU.unit_spec
  let a := 5 * coefficient * t * (2^m*t+1)
  have hmul : (x-1) * (v : O) = 2^m*a := by rw [hv]; dsimp [g,a]; linear_combination -h
  have hval : (x-1) = 2^m*(a*(↑v⁻¹ : O)) := by
    calc x-1 = ((x-1)*(v : O)) * (↑v⁻¹ : O) := by simp
         _ = _ := by rw [hmul, mul_assoc]
  have hvinv : ρ (↑v⁻¹ : O) = 1 := by
    have he := congrArg ρ (Units.mul_inv v)
    simpa only [map_mul, hv, hg, one_mul, map_one] using he
  have ha : ρ (a*(↑v⁻¹ : O) - coefficient) = 0 := by
    simp only [a, map_sub, map_mul, map_add, map_one, map_ofNat, map_pow,
      h2, zero_pow (by omega : m ≠ 0), h5, ht, hvinv, zero_add,
      one_mul, mul_one, sub_self]
  change a*(↑v⁻¹ : O) - coefficient ∈ RingHom.ker ρ at ha
  rw [ker_reduction, maximal, Ideal.mem_span_singleton] at ha
  obtain ⟨y,hy⟩ := ha
  exact ⟨y, by rw [hval, pow_succ]; linear_combination (2:O)^m * hy⟩

/-- The centered abscissa lifts from the completed integer ring with a controlled residue at every depth. -/
theorem disk_centered_abscissa (v : ElevenRealField) (z : ℚ) (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1) :
    ∃ (m : ℕ) (s : O), 1 ≤ m ∧ ι s = embed v - 1 ∧
      (2 : O)^(m+1) ∣ s - 2^m*coefficient := by
  obtain ⟨m,t,hm,ht,hw⟩ := rational_disk_parameter hz hd
  have hw' : 2*(z : K) = ι ((2:O)^m*t) := by simpa only [map_mul, map_pow, map_ofNat] using hw
  have hπ : embed (2-realTraceElement) = ι (5*coefficient) := by
    rw [five_mul_coefficient]
    exact embed_integral (2-elevenRealTrace)
  have he := congrArg embed h
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ratCast] at he
  rw [← map_sub, hπ, map_ofNat, hw'] at he
  have hpow : (embed v)^5 = ι (1 + 5*coefficient*(2^m*t)*(2^m*t+1)) := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at he ⊢
    linear_combination -he
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := O) (by decide : 0 < 5) (hpow ▸ isIntegral_algebraMap)
  have hring : 5*coefficient*(2^m*t)*(2^m*t+1) = x^5-1 := by
    apply IsFractionRing.injective O K
    simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat] at he ⊢
    rw [hx]
    exact he
  exact ⟨m,x-1,hm,by rw [map_sub,hx,map_one],abscissa_congruence m hm t x ht hring⟩

/-- Every noncentral disk point either has the shallow residue or belongs to a deep chart-coordinate set. -/
theorem disk_chart_levels (v : ElevenRealField) (z : ℚ) (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1) :
    ∃ s : O, ι s = embed v - 1 ∧
      ((4 : O) ∣ s - 2*coefficient ∨ ∃ k, (s,0) ∈ SCoord coefficient (k+2)) := by
  obtain ⟨m,s,hm,hs,hr⟩ := disk_centered_abscissa v z hz hd h
  refine ⟨s,hs,?_⟩
  rcases m with _ | (_ | k)
  · omega
  · left
    norm_num at hr
    exact hr
  · exact Or.inr ⟨k,hr,dvd_zero _⟩

open ElevenHalvingDescent ElevenAffineRing ElevenCurveLocalization ElevenSelmerUnits
  ElevenGeometricDescent ElevenDiskKummer ElevenDyadicMatrix

/-- The uniform coordinate bound supplies the disk coverage for the real halving endpoint.
Only the shallow character and identification of the chart on the disk remain in this step. -/
theorem coversDisk_of_chart
    (χ : SquareClass LocalBranchField →* Multiplicative (Fin 27 → ZMod 2))
    {Δ₁ Δ₂ : O → O → O} (hΔ : ChartDoubling Δ₁ Δ₂)
    (cls : O × O → ClassGroup (CoordinateRing (embed elevenCurveConstant)))
    (hsq : ∀ e : O × O, (2 : O) ∣ e.1 → (2 : O) ∣ e.2 →
      cls e ^ 2 = cls (Δ₁ e.1 e.2, Δ₂ e.1 e.2))
    (hB : ∀ e ∈ SCoord coefficient 1, (χ (elevenLocalKummer (cls e))).toAdd = targetB)
    (shallow : ∀ s : O, (4 : O) ∣ s - 2*coefficient →
      (χ (elevenLocalKummer (cls (s,0)))).toAdd = targetA)
    (onDisk : ∀ v (z : ℚ), ¬ 2 ∣ z.den →
      ∀ h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1,
        z ≠ 0 → ∀ s : O, ι s = embed v - 1 → elevenLocalize (diskDivisor v z h) = cls (s,0)) :
    CoversDisk (LocalHalving.ofChart χ hΔ cls coefficient hsq hB) := by
  intro v z hd h hz
  obtain ⟨s,hs,hr⟩ := disk_chart_levels v z hz hd h
  rw [onDisk v z hd h hz s hs]
  rcases hr with ha | ⟨k,hk⟩
  · exact Or.inl (shallow s ha)
  · exact Or.inr ⟨k+1,(s,0),hk,rfl⟩

end Proofs.Beal.ElevenChartDiskDepth
