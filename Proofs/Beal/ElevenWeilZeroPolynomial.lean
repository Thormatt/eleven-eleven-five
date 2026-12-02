module

public import Proofs.Beal.ElevenWeilCharacterJensen
public import Mathlib.Analysis.Meromorphic.FactorizedRational

/-! # Removing the zeros in the radius-four Jensen disk -/

@[expose] public noncomputable section
namespace Proofs.Beal.ElevenWeilZeroPolynomial

open Complex NumberField Metric Set MeromorphicOn Filter
open ElevenWeilCharacterJensen ElevenWeilCharacterZeros
open scoped Classical NumberField Topology

/-- The multiplicity of a zero in the reference disk, zero off its divisor. -/
def multiplicity (f : ℂ → ℂ) (t : ℝ) (p : ℂ) : ℕ :=
  (divisor f (closedBall (referencePoint t) 4) p).toNat

/-- The ordinary monic product removing all the zeros in the closed radius-four disk. -/
def zeroPolynomial (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  ∏ p ∈ localZeros f t, (z-p) ^ multiplicity f t p

theorem sum_multiplicity {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℝ) :
    (∑ p ∈ localZeros f t, (multiplicity f t p : ℤ)) = localZeroCount f t := by
  let S := closedBall (referencePoint t) 4
  have ha : AnalyticOnNhd ℂ f S := fun z _ => hf.analyticAt z
  rw [localZeroCount, finsum_eq_sum _ ((divisor f S).finiteSupport (isCompact_closedBall ..))]
  apply Finset.sum_congr rfl
  exact fun p _ => Int.toNat_of_nonneg (ha.divisor_nonneg p)

private theorem product_analytic (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w => ∏ p ∈ Z, (w-p) ^ m p) z :=
  Z.analyticAt_fun_prod (f := fun p w => (w-p)^m p) fun p _ => by fun_prop

/-- For points at distance five from the centre, each removed linear factor has norm at least one. -/
theorem one_le_norm_on_sphere {f : ℂ → ℂ} (t : ℝ) {z : ℂ} (hz : z ∈ sphere (referencePoint t) 5) :
    1 ≤ ‖zeroPolynomial f t z‖ := by
  rw [zeroPolynomial, norm_prod]
  apply Finset.one_le_prod₀
  intro p hp
  rw [norm_pow]
  apply one_le_pow₀
  have hmem : p ∈ (divisor f (closedBall (referencePoint t) 4)).support := by
    simpa only [localZeros, Set.Finite.mem_toFinset] using hp
  have hd : dist p (referencePoint t) ≤ 4 := (divisor f _).supportWithinDomain hmem
  have he : dist z (referencePoint t) = 5 := hz
  rw [← dist_eq_norm]
  linarith [dist_triangle z p (referencePoint t)]

private theorem eqOn_closed_of_codiscrete {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (he : f =ᶠ[codiscreteWithin (closedBall c r)] g) : EqOn f g (closedBall c r) := by
  have hball : EqOn f g (ball c r) := by
    intro z hz
    have hzc := ball_subset_closedBall hz
    have hn : ∀ᶠ w in 𝓝[≠] z, w ∈ closedBall c r :=
      nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have hp := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp he z hzc
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hf z hzc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg z hzc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hp.mp (hn.mono fun _ hw h => h hw))
  exact hball.of_subset_closure hf.continuousOn hg.continuousOn ball_subset_closedBall
    (by rw [closure_ball c hr.ne'])

/-- Extract on the larger disk and put back its annular factors. The residual is analytic on
the closed radius-five disk and has no zeros in the closed radius-four disk. -/
theorem exists_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) {t : ℝ} (hc : f (referencePoint t) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (referencePoint t) 5) ∧
      (∀ z ∈ closedBall (referencePoint t) 4, g z ≠ 0) ∧
      EqOn f (fun z => zeroPolynomial f t z * g z) (closedBall (referencePoint t) 5) := by
  let S := closedBall (referencePoint t) 5
  let D := divisor f S
  have ha : AnalyticOnNhd ℂ f S := fun z _ => hf.analyticAt z
  have hcS : referencePoint t ∈ S := mem_closedBall_self (by norm_num)
  have hcentre : meromorphicOrderAt f (referencePoint t) = 0 :=
    (hf.analyticAt _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hc
  have ho (w : S) : meromorphicOrderAt f w ≠ ⊤ :=
    ha.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected hcS w.2 (by simp [hcentre])
  have hfin := D.finiteSupport (isCompact_closedBall ..)
  let Z := hfin.toFinset
  let m (p : ℂ) : ℕ := (D p).toNat
  let P (z : ℂ) := ∏ p ∈ Z, (z-p)^m p
  let Q (z : ℂ) := ∏ p ∈ Z \ localZeros f t, (z-p)^m p
  have hz5 (p : ℂ) : p ∈ Z ↔ p ∈ S ∧ f p = 0 := by
    rw [show Z = hfin.toFinset from rfl, hfin.mem_toFinset]
    change p ∈ Function.support (divisor f S) ↔ _
    rw [← ha.meromorphicNFOn.zero_set_eq_divisor_support ho]
    rfl
  have h45 : closedBall (referencePoint t) 4 ⊆ S := closedBall_subset_closedBall (by norm_num)
  have hsub : localZeros f t ⊆ Z := by
    intro p hp
    obtain ⟨h4, hzero⟩ := (mem_localZeros_iff hf hc p).mp hp
    exact (hz5 p).mpr ⟨h45 h4, hzero⟩
  have heP : (∏ᶠ p, (· - p) ^ D p) = P := by
    rw [Function.FactorizedRational.finprod_eq_fun hfin]
    funext z
    change (∏ᶠ p, (z-p)^D p) = ∏ p ∈ Z, (z-p)^m p
    rw [finprod_eq_prod_of_mulSupport_subset (s := Z) _ (by
      intro p hp
      apply hfin.mem_toFinset.mpr
      change D p ≠ 0
      intro he
      exact hp (by simp [he]))]
    apply Finset.prod_congr rfl
    intro p _
    rw [← zpow_natCast, show (m p : ℤ) = D p from Int.toNat_of_nonneg (ha.divisor_nonneg p)]
  have hsplit (z : ℂ) : P z = zeroPolynomial f t z * Q z := by
    unfold P Q zeroPolynomial
    rw [← Finset.prod_sdiff (f := fun p => (z-p)^m p) hsub, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨h4, _⟩ := (mem_localZeros_iff hf hc p).mp hp
    have ha4 : AnalyticOnNhd ℂ f (closedBall (referencePoint t) 4) := fun w _ => hf.analyticAt w
    simp only [m, D, multiplicity, ha.divisor_apply (h45 h4), ha4.divisor_apply h4]
  obtain ⟨u, hu, hnu, heu⟩ := ha.meromorphicOn.extract_zeros_poles ho hfin
  have hp : AnalyticOnNhd ℂ P S := fun z _ => product_analytic Z m z
  have hpoint : EqOn f (fun z => P z * u z) S := by
    apply eqOn_closed_of_codiscrete (by norm_num : 0 < (5 : ℝ)) ha (hp.mul hu)
    filter_upwards [heu] with z hz
    change f z = (∏ᶠ p, (· - p) ^ D p) z * u z at hz
    rwa [heP] at hz
  refine ⟨fun z => Q z * u z, (fun z hz => (product_analytic _ m z).mul (hu z hz)), ?_, ?_⟩
  · intro z hz
    apply mul_ne_zero _ (hnu ⟨z,h45 hz⟩)
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro he
    subst p
    obtain ⟨hZ, hnot⟩ := Finset.mem_sdiff.mp hp
    exact hnot ((mem_localZeros_iff hf hc z).mpr ⟨hz, ((hz5 z).mp hZ).2⟩)
  · intro z hz
    calc
      f z = P z * u z := hpoint hz
      _ = zeroPolynomial f t z * (Q z * u z) := by rw [hsplit z, mul_assoc]

/-- The factorization for the actual entire completion of an ordinary nontrivial sign character. -/
theorem completed_exists_factor (K : Type*) [Field K] [NumberField K]
    (χ : ClassGroup (𝓞 K) →* ℤˣ) (hχ : χ ≠ 1) (t : ℝ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (referencePoint t) 5) ∧
      (∀ z ∈ closedBall (referencePoint t) 4, g z ≠ 0) ∧
      EqOn (completed K χ hχ) (fun z => zeroPolynomial (completed K χ hχ) t z * g z)
        (closedBall (referencePoint t) 5) :=
  exists_factor (entire K χ hχ) (nonzero_right K χ hχ (by norm_num [referencePoint]))

end Proofs.Beal.ElevenWeilZeroPolynomial
