module

public import Proofs.Beal.ElevenChartActualSquare
public import Proofs.Beal.ElevenChartDiskBranch
public import Proofs.Beal.ElevenChartCharacters

/-! # The actual local chart in the signed residual descent -/

@[expose] public section

namespace Proofs.Beal.ElevenChartResidual

open Polynomial ElevenDyadicCompletion ElevenChartKummer ElevenChartGraphs ElevenChartModel
  ElevenAffineRing ElevenChartPoints ElevenCurveLocalization ElevenChartHalving ElevenHalvingDescent

local notation "O" => ElevenDyadicCompletion.Ring
local notation "K" => LocalField
local notation "ι" => algebraMap O K
local notation "F" => branchPolynomial (embed elevenCurveConstant)
local notation "B" => (C (pi^3) : K[X])
local notation "H" => (C (1/2 : K) : K[X])

private theorem curve_in_good_coordinates : (F).comp xInGood = (B*H)^2 + goodPolynomial*B^2 := by
  have h : (QuadraticAlgebra.omega : MonicRing) * QuadraticAlgebra.omega =
      algebraMap K[X] MonicRing F := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hh := congrArg toMonic.symm h
  rw [map_mul,toMonic_symm_omega,toMonic_symm_base] at hh
  have hr := congrArg QuadraticAlgebra.re hh
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,zero_add,add_zero,
    zero_mul,mul_zero,mul_one] at hr
  linear_combination -hr

/-- A root of the good-model curve modulo its chart abscissa gives a compatible monic Mumford pair. -/
theorem monic_ordinate_compatible (a b : K) (r : K[X])
    (hr : goodU a b ∣ r^2+r-goodPolynomial) :
    chartU a b ∣ F-(monicV r)^2 := by
  have ht : 2*H = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (C : K →+* K[X]) (by norm_num : (2:K)*(1/2) = 1)
  obtain ⟨q,hq⟩ := hr
  have hf := congrArg (fun p : K[X] => p.comp sInMonic) curve_in_good_coordinates
  simp only [comp_assoc,xInGood_comp_sInMonic,comp_X,add_comp,mul_comp,pow_comp,C_comp] at hf
  have hr' := congrArg (fun p : K[X] => p.comp sInMonic) hq
  simp only [sub_comp,add_comp,pow_comp,mul_comp] at hr'
  refine ⟨-(C (pi^4)) * q.comp sInMonic, ?_⟩
  rw [chartU_eq_scaled,monicV,hf]
  have hscale : B^2 = C (pi^2)*C (pi^4) := by rw [← map_pow, ← map_mul]; congr 1; ring
  linear_combination -(B^2)*hr' - B^2*(r.comp sInMonic)*ht -
    ((goodU a b).comp sInMonic)*(q.comp sInMonic)*hscale

open ElevenChartActualSquare
open ElevenDyadicLocalSquares (localCharacter localCharacter_columns)
open ElevenChartDoubling (omega elevenF omega_isBranch chartDelta₁ chartDelta₂ eleven_chartDoubling
  two_dvd_elevenF_coeff_zero)
open ElevenChartDiskDepth ElevenChartDiskBranch ElevenChartCharacters

private theorem branch_at (a b : O) (ha : 2 ∣ a) (hb : 2 ∣ b) :
    (2 : O) ∣ (omega elevenF a b).coeff 0 ∧
    goodU (ι a) (ι b) ∣ ((omega elevenF a b).map ι)^2+(omega elevenF a b).map ι-goodPolynomial := by
  have hr := omega_isBranch two_dvd_elevenF_coeff_zero ha hb
  have hd : ElevenChartDoubling.chartU a b ∣ ElevenChartDoubling.quartic a b :=
    dvd_pow_self _ (by decide : 2 ≠ 0)
  obtain ⟨q,hq⟩ := hd.trans hr.2.2
  refine ⟨hr.2.1, q.map ι, ?_⟩
  have hh := congrArg (Polynomial.map ι) hq
  simpa only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
    map_elevenF,map_chartU] using hh

theorem actualChart_level_one (e : O × O) (he : e ∈ SCoord coefficient 1) :
    (localCharacter (elevenLocalKummer (actualClass e))).toAdd = ElevenDyadicMatrix.targetB := by
  obtain ⟨h₁,h₂⟩ := two_dvd_of_mem_SCoord he
  exact chartClass_level_one he _ _ (monic_ordinate_compatible _ _ _ (branch_at _ _ h₁ h₂).2)

/-- The local descent on the actual dyadic class group of the curve. -/
noncomputable def localHalving : LocalHalving localCharacter :=
  LocalHalving.ofChart _ eleven_chartDoubling actualClass coefficient actualClass_sq actualChart_level_one

/-- Every signed rational disk divisor is captured by the local descent. -/
theorem covers_rational_disk : CoversDisk localHalving := by
  intro v z hd h hz
  obtain ⟨s,hs,ha | ⟨k,hk⟩⟩ := disk_chart_levels v z hz hd h
  · exact Or.inl (localized_disk_shallow v z hd h hz s hs ha)
  · refine Or.inr ⟨k+1,(s,0),hk,?_⟩
    have hon := onDisk_of_even_chart (omega elevenF) (fun t ht => by
      simpa only [map_zero] using branch_at t 0 ht (dvd_zero _)) v z hd h hz s hs
    simpa only [actualClass,chartOrdinate,map_zero] using hon.symm

/-- For the signed primitive (11,11,5) residual equation, only oddness of the
degree-25 field's ordinary class number remains as an arithmetic input. -/
theorem eleven_residual_of_odd (hodd : Odd (NumberField.classNumber ElevenSelmerField))
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  eleven_residual_of_local_halving localHalving covers_rational_disk localCharacter_columns
    hodd a b c h h10

end Proofs.Beal.ElevenChartResidual
