module

public import Proofs.Beal.ElevenWeilLogPole
public import Proofs.Beal.ElevenWeilRectPole

/-! # A finite rectangle formula for the weighted zeros of an analytic function -/

@[expose] public noncomputable section

namespace Proofs.Beal.ElevenWeilRectResidues

open Complex Filter Set ElevenWeilLogPole ElevenWeilRectPole
open scoped Topology Classical ComplexOrder

private theorem eventually_notMem (S : Finset ℂ) {z : ℂ} (hz : z ∉ S) :
    ∀ᶠ w in 𝓝 z, w ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz

/-- Analytic local extensions across a finite set fit together after replacing just the
values at the points in that set. -/
theorem fill_singularities {D : Set ℂ} (S : Finset ℂ) (F : ℂ → ℂ)
    (hreg : ∀ z ∈ D, z ∉ S → AnalyticAt ℂ F z)
    (hext : ∀ p ∈ S, ∃ r : ℂ → ℂ, AnalyticAt ℂ r p ∧ F =ᶠ[𝓝[≠] p] r) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G D ∧ ∀ z ∉ S, G z = F z := by
  choose r hr he using hext
  let G := fun z => if h : z ∈ S then r z h z else F z
  refine ⟨G, ?_, fun z hz => dite_eq_right hz⟩
  intro z hz
  by_cases hm : z ∈ S
  · apply (hr z hm).congr
    have avoid := eventually_notMem (S.erase z) (Finset.notMem_erase z S)
    filter_upwards [avoid, eventually_nhdsWithin_iff.mp (he z hm)] with w hw hloc
    by_cases h : w=z
    · subst w
      simp [G, hm]
    · have hS : w ∉ S := fun m => hw (Finset.mem_erase.mpr ⟨h,m⟩)
      simpa only [G, dite_eq_right hS] using (hloc h).symm
  · apply (hreg z hz hm).congr
    filter_upwards [eventually_notMem S hm] with w hw
    simp [G, hw]

/-- If F has known simple principal parts at finitely many strictly interior points and is
analytic everywhere else on the closed rectangle, its boundary integral sums those residues. -/
theorem finite_residues {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (S : Finset ℂ) (w F : ℂ → ℂ)
    (hS : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hreg : ∀ z ∈ (Icc a b ×ℂ Icc c d), z ∉ S → AnalyticAt ℂ F z)
    (hlocal : ∀ p ∈ S, ∃ r : ℂ → ℂ, AnalyticAt ℂ r p ∧ ∀ᶠ z in 𝓝[≠] p,
      F z = w p * (z-p)⁻¹ + r z) :
    boundary a b c d F = (2*Real.pi*I) * ∑ p ∈ S, w p := by
  let pole := fun (p z : ℂ) => w p * (z-p)⁻¹
  let H := fun z => ∑ p ∈ S, pole p z
  have hsummand (p z : ℂ) (hne : z ≠ p) : AnalyticAt ℂ (pole p) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne))
  have hregular (z : ℂ) (hz : z ∈ (Icc a b ×ℂ Icc c d)) (hm : z ∉ S) :
      AnalyticAt ℂ (fun z => F z - H z) z :=
    (hreg z hz hm).sub (Finset.analyticAt_fun_sum _ fun p hp => hsummand _ _ (fun h => hm (h ▸ hp)))
  have hremove (p : ℂ) (hp : p ∈ S) : ∃ r : ℂ → ℂ, AnalyticAt ℂ r p ∧
      (fun z => F z - H z) =ᶠ[𝓝[≠] p] r := by
    obtain ⟨g,hg,hl⟩ := hlocal p hp
    refine ⟨fun z => g z - ∑ q ∈ S.erase p, pole q z, hg.sub
      (Finset.analyticAt_fun_sum _ (fun q hq => hsummand _ _ (Finset.mem_erase.mp hq).1.symm)), ?_⟩
    filter_upwards [hl] with z hz
    have he := Finset.add_sum_erase S (fun q => pole q z) hp
    change F z - ∑ q ∈ S, pole q z = _
    rw [← he, hz]
    change pole p z + g z - (pole p z + _) = _
    abel
  obtain ⟨G,hG,hagree⟩ := fill_singularities S _ hregular hremove
  have hEdge (p : ℂ) (hp : p ∈ S) : EdgeIntegrable a b c d (pole p) :=
    ((edgeIntegrable_inv_sub p (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2.1 (hS p hp).2.2.2)).const_mul _
  have hAway (z : ℂ) (hm : z ∉ S) : F z = G z + H z := by rw [hagree z hm]; abel
  have hside : boundary a b c d F = boundary a b c d (fun z => G z + H z) := by
    apply boundary_congr
    · intro x _
      apply hAway _; intro m
      simpa using (hS _ m).2.2.1
    · intro x _
      apply hAway _; intro m
      simpa using (hS _ m).2.2.2
    · intro y _
      apply hAway _; intro m
      simpa using (hS _ m).2.1
    · intro y _
      apply hAway _; intro m
      simpa using (hS _ m).1
  rw [hside, boundary_add (edgeIntegrable_of_continuousOn hab hcd hG.continuousOn)
    (EdgeIntegrable.sum S pole hEdge), boundary_eq_zero hab hcd hG.continuousOn
    (hG.differentiableOn.mono (fun z hz => ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩)),
    zero_add, boundary_sum S pole hEdge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show pole p = fun z => w p * (z-p)⁻¹ from rfl, boundary_const_mul,
    boundary_inv_sub p (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2.1 (hS p hp).2.2.2, mul_comm]

/-- The boundary integral is exactly the finite weighted sum of the enclosed zeros,
counted with their analytic multiplicities. -/
theorem weighted_zero_sum {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (S : Finset ℂ) {f Φ : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (hΦ : ∀ z, AnalyticAt ℂ Φ z)
    (hS : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hc : ∀ z ∈ (Icc a b ×ℂ Icc c d), f z = 0 → z ∈ S)
    (hn : ∀ p ∈ S, analyticOrderAt f p ≠ ⊤) :
    boundary a b c d (fun z => Φ z * logDeriv f z) =
      (2*Real.pi*I) * ∑ p ∈ S, (analyticOrderNatAt f p : ℂ) * Φ p := by
  apply finite_residues hab hcd S (fun p => (analyticOrderNatAt f p : ℂ) * Φ p) _ hS
  · intro z hz hm
    exact (hΦ z).mul ((hf z).deriv.div (hf z) (fun h => hm (hc z hz h)))
  · intro p hp
    simpa only [div_eq_mul_inv] using weighted_principal_part (hf p) (hΦ p) (hn p hp)

end Proofs.Beal.ElevenWeilRectResidues
