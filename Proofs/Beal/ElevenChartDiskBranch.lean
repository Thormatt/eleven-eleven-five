module

public import Proofs.Beal.ElevenChartGraphs
public import Proofs.Beal.ElevenChartDiskDepth

/-! # The positive graph on the rational disk

An integral graph ordinate with even constant coefficient takes even values
at both disk abscissas. The two roots of W²+W=F are distinguished by reduction,
so the graph contains the marked center and the actual disk point.
-/

@[expose] public section

namespace Proofs.Beal.ElevenChartDiskBranch

open NumberField Polynomial ElevenGoodReduction ElevenDyadicCompletion ElevenChartKummer
  ElevenChartModel ElevenChartGraphs ElevenChartPoints ElevenCurveLocalization ElevenDiskKummer

local notation "O" => ElevenDyadicCompletion.Ring
local notation "K" => ElevenDyadicCompletion.LocalField
local notation "ι" => algebraMap O K
local notation "ρ" => ElevenDyadicCompletion.reduction

private theorem red_zero {x : O} (hx : (2 : O) ∣ x) : ρ x = 0 := by
  change x ∈ RingHom.ker ρ
  rwa [ker_reduction, maximal, Ideal.mem_span_singleton]

private theorem even_root_unique {x y : O} (hx : ρ x = 0) (hy : ρ y = 0)
    (h : x^2+x = y^2+y) : x = y := by
  have he : (x-y)*(x+y+1) = 0 := by linear_combination h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp he).resolve_right
  intro hz
  have := congrArg ρ hz
  simp [hx,hy] at this

private theorem disk_s_even (v : ElevenRealField) (z : ℚ) (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1)
    {s : O} (hs : ι s = embed v-1) : (2 : O) ∣ s := by
  obtain ⟨m,s',hm,hs',hcong⟩ := ElevenChartDiskDepth.disk_centered_abscissa v z hz hd h
  have hsame := (IsFractionRing.injective O K) (hs'.trans hs.symm)
  subst s'
  have h1 := (dvd_pow_self (2 : O) (by omega : m+1 ≠ 0)).trans hcong
  have h2 := (dvd_pow_self (2 : O) (by omega : m ≠ 0)).mul_right coefficient
  simpa only [sub_add_cancel] using dvd_add h1 h2

private theorem disk_good_equation (v : ElevenRealField) (z : ℚ)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1)
    {s : O} (hs : ι s = embed v-1) :
    goodPolynomial.eval (ι s) = (2*(z : K))^2+2*(z : K) := by
  have he : pi * (2*(z : K)) * (2*(z : K)+1) = (embed v)^5-1 := by
    simpa only [pi,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_ratCast] using
      congrArg embed h
  simp only [goodPolynomial, eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_one, eval_X, hs,
    add_sub_cancel]
  field_simp [ElevenChartModel.pi_ne_zero]
  linear_combination -he

/-- The branch polynomial may have any degree, so a quartic Hensel representative can be used directly. -/
theorem branch_values (v : ElevenRealField) (z : ℚ) (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1)
    {s : O} (hs : ι s = embed v-1) (r : O[X]) (hr : (2 : O) ∣ r.coeff 0)
    (hroot : goodU (ι s) 0 ∣ (r.map ι)^2+r.map ι-goodPolynomial) :
    (r.map ι).eval 0 = 0 ∧ (r.map ι).eval (ι s) = 2*(z : K) := by
  have hρ₀ : ρ (r.eval 0) = 0 := by simpa only [coeff_zero_eq_eval_zero] using red_zero hr
  have hρs : ρ (r.eval s) = 0 := by
    rw [← eval_map_apply, red_zero (disk_s_even v z hz hd h hs), eval_zero_map]
    exact hρ₀
  have eq_at (x : K) (hx : (goodU (ι s) 0).eval x = 0) :
      (r.map ι).eval x ^ 2 + (r.map ι).eval x = goodPolynomial.eval x := by
    obtain ⟨q,hq⟩ := hroot
    have he := congrArg (Polynomial.eval x) hq
    simpa only [eval_mul, eval_sub, eval_add, eval_pow, hx, zero_mul, sub_eq_zero] using he
  have h0 := eq_at 0 (by simp [goodU])
  have hp := eq_at (ι s) (by simp [goodU,pow_two])
  rw [disk_good_equation v z h hs, eval_map_apply] at hp
  obtain ⟨m,t,hm,_,ht⟩ := rational_disk_parameter hz hd
  let w : O := 2^m*t
  have hw : 2*(z : K) = ι w := by simpa only [w,map_mul,map_pow,map_ofNat] using ht
  have hwρ := red_zero ((dvd_pow_self (2 : O) (by omega : m ≠ 0)).mul_right t)
  have hx : r.eval s = w := by
    apply even_root_unique hρs hwρ
    apply IsFractionRing.injective O K
    change ι ((r.eval s)^2 + r.eval s) = ι (w^2+w)
    simpa only [map_add,map_pow] using hp.trans (congrArg (fun a : K => a^2+a) hw)
  have hx0 : r.eval 0 = 0 := by
    apply even_root_unique hρ₀ (map_zero ρ)
    apply IsFractionRing.injective O K
    simpa only [map_pow,map_add,map_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
      eval_zero_map,goodPolynomial,eval_mul,eval_C,eval_sub,eval_pow,eval_add,eval_one,
      eval_X,add_zero,one_pow,sub_self,mul_zero] using h0
  exact ⟨by rw [eval_zero_map,hx0,map_zero], by rw [eval_map_apply,hx,← hw]⟩

private theorem s_at_diskX (v : ElevenRealField) : sInMonic.eval (diskX v) = embed v-1 := by
  change (C pi⁻¹ * X - 1 : K[X]).eval (embed ((2-realTraceElement)*v)) = _
  simp only [eval_sub,eval_mul,eval_one,eval_X,eval_C,map_mul]
  change pi⁻¹ * (pi * embed v) - 1 = _
  rw [← mul_assoc,inv_mul_cancel₀ ElevenChartModel.pi_ne_zero,one_mul]

private theorem monicV_at {p : K[X]} (v : ElevenRealField) (z : ℚ)
    (hv : p.eval (embed v-1) = 2*(z : K)) : (monicV p).eval (diskX v) = diskY z := by
  simp only [monicV,eval_pow,eval_mul,eval_C,eval_add,eval_comp,s_at_diskX,hv,diskY,map_div₀,map_mul,
    map_pow,map_add,map_one,map_ofNat,map_ratCast]
  change pi^3 * (2*(z : K) + 1/2) = pi^3 * (1+4*(z : K))/2
  ring

/-- The positive graph quotient identifies precisely the actual localized disk divisor. -/
theorem disk_eq_positive_graph (v : ElevenRealField) (z : ℚ) (hz : z ≠ 0) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1)
    {s : O} (hs : ι s = embed v-1) (r : O[X]) (hr : (2 : O) ∣ r.coeff 0)
    (hroot : goodU (ι s) 0 ∣ (r.map ι)^2+r.map ι-goodPolynomial) :
    elevenLocalize (diskDivisor v z h) = chartClass (ι s) 0 (monicV (r.map ι)) centerClass := by
  obtain ⟨h₀,h₁⟩ := branch_values v z hz hd h hs r hr hroot
  have hA := monicV_at (p := r.map ι) 1 0 (by simpa using h₀)
  have hB := monicV_at (p := r.map ι) v z (hs ▸ h₁)
  have hne : diskX 1 ≠ diskX v := by
    intro he
    have hx := congrArg (fun x => sInMonic.eval x) he
    rw [s_at_diskX, s_at_diskX, sub_left_inj] at hx
    exact disk_abscissa_ne_one v z hd h hz (embed.injective hx.symm)
  have hdvd : chartU (embed v-1) 0 ∣ diskChord v z - monicV (r.map ι) := by
    rw [chartU_disk]
    apply (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).mul_dvd
    · apply dvd_iff_isRoot.mpr
      simp [IsRoot, diskChord, chord, hA]
    · apply dvd_iff_isRoot.mpr
      simp [IsRoot, diskChord, chord, hB, div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
  rw [hs,elevenLocalize_disk_eq_chartClass v z hd h hz]
  unfold chartClass
  congr 1
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact ElevenMumfordReduce.mumfordIdeal_congr hdvd

/-- Disk identification from the two properties of the positive branch at even coordinates. -/
theorem onDisk_of_even_chart (r : O → O → O[X])
    (root : ∀ s : O, (2 : O) ∣ s → (2 : O) ∣ (r s 0).coeff 0 ∧
      goodU (ι s) 0 ∣ ((r s 0).map ι)^2+(r s 0).map ι-goodPolynomial)
    (v : ElevenRealField) (z : ℚ) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement)*(2*(z : ElevenRealField))*(2*(z : ElevenRealField)+1) = v^5-1)
    (hz : z ≠ 0) (s : O) (hs : ι s = embed v-1) :
    elevenLocalize (diskDivisor v z h) = chartClass (ι s) 0 (monicV ((r s 0).map ι)) centerClass := by
  obtain ⟨he,hr⟩ := root s (disk_s_even v z hz hd h hs)
  exact disk_eq_positive_graph v z hz hd h hs _ he hr

end Proofs.Beal.ElevenChartDiskBranch
