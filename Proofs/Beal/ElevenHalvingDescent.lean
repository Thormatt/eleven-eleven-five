module

public import Proofs.Beal.ElevenOddDescent
public import Proofs.Beal.ElevenLocalTorsion
public import Proofs.Beal.ElevenChartHalving

/-! # Residual descent by a chain of local halves

B55's chart replaces a local logarithm by an exceptional deepest half. At every
earlier step the local character vanishes on a square, so the global class also
has a half. The local absence of two-torsion identifies these two halves.
-/

@[expose] public section

namespace Proofs.Beal.ElevenHalvingDescent

open NumberField ElevenAffineRing ElevenAffinePoints ElevenKummerHom ElevenSelmerUnits
  ElevenKummerCharacters ElevenOddKummerSpan ElevenCurveLocalization ElevenDyadicCompletion
  ElevenDyadicMatrix ElevenCharacterTable ElevenGeometricDescent ElevenDiskKummer

local notation "G" => ClassGroup (CoordinateRing elevenCurveConstant)
local notation "J" => ClassGroup (CoordinateRing (embed elevenCurveConstant))
local notation "V" => Multiplicative (Fin 27 → ZMod 2)

variable (χ : SquareClass LocalBranchField →* V)

private theorem local_sq_injective {P Q : J} (h : P^2 = Q^2) : P = Q := by
  apply div_eq_one.mp
  apply ElevenLocalTorsion.localClassGroup_no_two_torsion
  rw [div_pow, h, div_self']

/-- No local root of a global class can carry one of the two exceptional vectors
when the successive global halves are detected by the certified columns. -/
theorem excludes_exceptional_root
    (cols : ∀ j, (restrictedCharacters χ (classRepresentative j)).toAdd = fun i ↦ localization i j)
    (span : ElevenDyadicDescent.RepresentativesSpan) (P : J)
    (hex : (χ (elevenLocalKummer P)).toAdd = targetA ∨ (χ (elevenLocalKummer P)).toAdd = targetB)
    (k : ℕ) (D : G) (hP : P^(2^k : ℕ) = elevenLocalize D) : False := by
  induction k generalizing D with
  | zero =>
    have he : P = elevenLocalize D := by simpa using hP
    rw [he, ← characters_commute] at hex
    obtain ⟨hA,hB⟩ := classCharacters_targets_excluded_of_span (restrictedCharacters χ) cols span D
    exact hex.elim hA hB
  | succ k ih =>
    have hs : (P^(2^k : ℕ))^2 = elevenLocalize D := by simpa only [← pow_mul, ← pow_succ] using hP
    have hz : (classCharacters (restrictedCharacters χ) D).toAdd = 0 := by
      rw [characters_commute, ← hs, map_pow, map_pow]
      funext i
      change (2 : ℕ) • _ = (0 : ZMod 2)
      simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
    obtain ⟨Q,hQ⟩ := ((classCharacters_zero_iff_isSquare_of_span (restrictedCharacters χ)
      cols span D).mp hz).exists_sq
    apply ih Q
    apply local_sq_injective
    rw [hs, ← map_pow, hQ]

/-- Geometric data of B55's halving route, with no-torsion supplied by B66. -/
structure LocalHalving where
  S : ℕ → Set J
  halve : ∀ n, ∀ P ∈ S (n+2), ∃ Q ∈ S (n+1), Q^2 = P
  classB : ∀ P ∈ S 1, (χ (elevenLocalKummer P)).toAdd = targetB

/-- The verified coordinate Hensel theorem supplies all halves once the actual chart
computes squaring, its doubling map satisfies the congruences, and level one has label B. -/
def LocalHalving.ofChart {R : Type*} [CommRing R] [IsAdicComplete (Ideal.span {(2 : R)}) R]
    {Δ₁ Δ₂ : R → R → R} (hΔ : ElevenChartHalving.ChartDoubling Δ₁ Δ₂)
    (cls : R × R → J) (c : R)
    (hsq : ∀ e : R × R, (2 : R) ∣ e.1 → (2 : R) ∣ e.2 →
      cls e ^ 2 = cls (Δ₁ e.1 e.2, Δ₂ e.1 e.2))
    (hB : ∀ e ∈ ElevenChartHalving.SCoord c 1, (χ (elevenLocalKummer (cls e))).toAdd = targetB) :
    LocalHalving χ where
  S n := cls '' ElevenChartHalving.SCoord c n
  halve := ElevenChartHalving.halve_classes hΔ cls hsq c
  classB := by rintro _ ⟨e, he, rfl⟩; exact hB e he

theorem LocalHalving.deepest {χ} (H : LocalHalving χ) (n : ℕ) (D : J) (hd : D ∈ H.S (n+1)) :
    ∃ P ∈ H.S 1, P^(2^n : ℕ) = D := by
  induction n generalizing D with
  | zero => exact ⟨D, hd, by simp⟩
  | succ n ih =>
    obtain ⟨Q,hQ,rfl⟩ := H.halve n D hd
    obtain ⟨P,hP,hPQ⟩ := ih Q hQ
    exact ⟨P,hP, by rw [pow_succ, pow_mul, hPQ]⟩

/-- Each noncentral disk divisor has the shallow character or belongs to a positive chart level. -/
def CoversDisk {χ} (H : LocalHalving χ) : Prop := ∀ u (z : ℚ), ¬2 ∣ z.den →
  ∀ h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = u^5-1,
    z ≠ 0 → (χ (elevenLocalKummer (elevenLocalize (diskDivisor u z h)))).toAdd = targetA ∨
      ∃ k, elevenLocalize (diskDivisor u z h) ∈ H.S (k+1)

/-- The original signed residual divisibility from the halving chart, the 22 character columns,
and oddness of the degree-25 class number. -/
theorem eleven_residual_of_local_halving {χ} (H : LocalHalving χ) (disk : CoversDisk H)
    (cols : ∀ j, (restrictedCharacters χ (classRepresentative j)).toAdd = fun i ↦ localization i j)
    (hodd : Odd (classNumber ElevenSelmerField)) (a b c : ℤ)
    (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b := by
  apply eleven_residual_of_disk_points _ a b c h h10
  intro u z hd he
  by_contra hz
  have hspan := classRepresentatives_span_of_odd hodd
  rcases disk u z hd he hz with hA | ⟨k,hk⟩
  · exact excludes_exceptional_root χ cols hspan _ (Or.inl hA) 0 (diskDivisor u z he) (by simp)
  · obtain ⟨P,hP,hPD⟩ := H.deepest k _ hk
    exact excludes_exceptional_root χ cols hspan P (Or.inr (H.classB P hP)) k (diskDivisor u z he) hPD

end Proofs.Beal.ElevenHalvingDescent
