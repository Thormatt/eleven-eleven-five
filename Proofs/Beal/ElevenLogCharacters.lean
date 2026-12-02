module

public import Proofs.Beal.ElevenGeometricDescent

/-! # Local characters from additive logarithm residues

A character killed by two descends through a pair of residues if the kernel
of the residue map consists of doubles. Two samples identify its values on
the two nonzero residue vectors which occur at maximal disk depth.
-/

@[expose] public section

namespace Proofs.Beal.ElevenLogCharacters

section Factor

variable {L R V : Type*} [AddCommGroup L] [AddCommGroup R] [AddCommGroup V]
variable (Λ : L →+ R) (α : L →+ V)
variable (h₂ : ∀ P : L, (2 : ℕ) • α P = 0)
variable (hker : ∀ P : L, Λ P = 0 → ∃ Q : L, (2 : ℕ) • Q = P)

include h₂ hker

theorem character_eq_of_residue_eq {P Q : L} (he : Λ P = Λ Q) : α P = α Q := by
  have h : Λ (P-Q) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨Z, hZ⟩ := hker _ h
  apply sub_eq_zero.mp
  rw [← map_sub, ← hZ, map_nsmul, h₂]

/-- The induced additive character on the image of the residue map. -/
noncomputable def rangeCharacter : Λ.range →+ V where
  toFun x := α x.property.choose
  map_zero' := by
    refine (character_eq_of_residue_eq Λ α h₂ hker ?_).trans (map_zero α)
    exact (0 : Λ.range).property.choose_spec.trans (map_zero Λ).symm
  map_add' x y := by
    refine (character_eq_of_residue_eq Λ α h₂ hker ?_).trans (map_add α _ _)
    rw [(x+y).property.choose_spec, map_add, x.property.choose_spec, y.property.choose_spec]
    rfl

@[simp] theorem rangeCharacter_apply (P : L) :
    rangeCharacter Λ α h₂ hker (Λ.rangeRestrict P) = α P :=
  character_eq_of_residue_eq Λ α h₂ hker (Λ.rangeRestrict P).property.choose_spec

/-- The total encoding allowed in the descent theorem. Points outside the image are sent to zero. -/
noncomputable def encode (r : R) : V := by
  classical
  exact if hr : r ∈ Λ.range then rangeCharacter Λ α h₂ hker ⟨r, hr⟩ else 0

@[simp] theorem encode_residue (P : L) : encode Λ α h₂ hker (Λ P) = α P := by
  classical
  rw [encode, dite_eq_left (show Λ P ∈ Λ.range from ⟨P,rfl⟩)]
  exact rangeCharacter_apply Λ α h₂ hker P

@[simp] theorem encode_zero : encode Λ α h₂ hker 0 = 0 := by
  simpa using encode_residue Λ α h₂ hker 0

/-- The zero vector and any two sampled vectors get their prescribed labels. -/
theorem exists_encoding_with_samples (PA PB : L) :
    ∃ e : R → V, e 0 = 0 ∧ (∀ P, α P = e (Λ P)) ∧
      e (Λ PA) = α PA ∧ e (Λ PB) = α PB :=
  ⟨encode Λ α h₂ hker, encode_zero Λ α h₂ hker, fun P => (encode_residue Λ α h₂ hker P).symm,
    encode_residue Λ α h₂ hker PA, encode_residue Λ α h₂ hker PB⟩

end Factor

section Disk

variable {L V O F : Type*} [AddCommGroup L] [AddCommGroup V]
  [CommRing O] [IsDomain O] [CharZero O] [CommRing F] [CharP F 2]

/-- Reduce both additive logarithm coordinates. -/
def residuePair (ρ : O →+* F) (p q : L →+ O) : L →+ F × F :=
  (ρ.toAddMonoidHom.comp p).prod (ρ.toAddMonoidHom.comp q)

/-- Shallow halves have zero character. At maximal depth, the parameter depth
selects which of the two sample characters occurs. No deeper half exists. -/
theorem half_character_and_bound (ρ : O →+* F) (p q : L →+ O) (α : L →+ V)
    (h₂ : ∀ P : L, (2 : ℕ) • α P = 0)
    (hker : ∀ P : L, residuePair ρ p q P = 0 → ∃ Q : L, (2 : ℕ) • Q = P)
    {π : F} (hπ : π ≠ 0) (PA PB : L)
    (hA : residuePair ρ p q PA = (π, π^2)) (hB : residuePair ρ p q PB = (π, 0))
    {D : L} {m n : ℕ} {L₁ L₂ : O}
    (h₁ : p D = 2^(m-1)*L₁) (hq : q D = 2^(m-1)*L₂)
    (r₁ : ρ L₁ = π) (r₂ : ρ L₂ = if m=1 then π^2 else 0)
    {P : L} (hP : (2^n : ℕ) • P = D) :
    n ≤ m-1 ∧ α P = if n = m-1 then (if m=1 then α PA else α PB) else 0 := by
  obtain ⟨hn, hr⟩ := dyadic_half_residues ρ p q h₁ hq (r₁.trans_ne hπ) hP
  change residuePair ρ p q P = _ at hr
  rw [r₁, r₂] at hr
  refine ⟨hn, ?_⟩
  by_cases he : n = m-1
  · rw [ite_eq_left he] at hr ⊢
    by_cases hm : m = 1
    · rw [ite_eq_left hm] at hr ⊢
      exact character_eq_of_residue_eq _ α h₂ hker (hr.trans hA.symm)
    · rw [ite_eq_right hm] at hr ⊢
      exact character_eq_of_residue_eq _ α h₂ hker (hr.trans hB.symm)
  · rw [ite_eq_right he] at hr ⊢
    exact (character_eq_of_residue_eq _ α h₂ hker
      (hr.trans (map_zero (residuePair ρ p q)).symm)).trans (map_zero α)

end Disk

section Subgroup

variable {L O F : Type*} [AddCommGroup L] [CommRing O] [CommRing F]
variable (U : AddSubgroup L) (N : ℕ) (hU : ∀ P : L, N • P ∈ U)

/-- Multiplication by an exponent of the reduction quotient lands in the reduction subgroup. -/
def multipleInto : L →+ U where
  toFun P := ⟨N • P, hU P⟩
  map_zero' := Subtype.ext (nsmul_zero _)
  map_add' _ _ := Subtype.ext (nsmul_add ..)

/-- Divide the coordinate of N·P by the unit N to extend a subgroup logarithm. -/
noncomputable def extendCoordinate (hN : IsUnit (N : O)) (p : U →+ O) : L →+ O :=
  (↑hN.unit⁻¹ : O) • p.comp (multipleInto U N hU)

@[simp] theorem extendCoordinate_apply (hN : IsUnit (N : O)) (p : U →+ O) (P : U) :
    extendCoordinate U N hU hN p (P : L) = p P := by
  change (↑hN.unit⁻¹ : O) * p (N • P) = p P
  have hc : (↑hN.unit⁻¹ : O) * (N : O) = 1 :=
    (congrArg ((↑hN.unit⁻¹ : O) * ·) hN.unit_spec.symm).trans (Units.inv_mul hN.unit)
  rw [map_nsmul, nsmul_eq_mul, ← mul_assoc, hc, one_mul]

/-- An odd multiple can be divided by two only if the original element can. -/
theorem half_of_odd_multiple {n : ℕ} (hn : Odd n) {P : L}
    (h : ∃ Q : L, (2 : ℕ) • Q = n • P) : ∃ Q : L, (2 : ℕ) • Q = P := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q - k • P, ?_⟩
  rw [nsmul_sub, hQ, hk, add_nsmul, one_nsmul, mul_nsmul, smul_comm k (2 : ℕ) P]
  abel

/-- It suffices to test the zero-fibre halving condition inside the reduction subgroup.
The half supplied there may lie anywhere in the ambient group. -/
theorem extended_kernel (hn : Odd N) (hN : IsUnit (N : O))
    (ρ : O →+* F) (p q : U →+ O)
    (hker : ∀ P : U, residuePair ρ p q P = 0 → ∃ Q : L, (2 : ℕ) • Q = (P : L))
    (P : L) (hP : residuePair ρ (extendCoordinate U N hU hN p)
      (extendCoordinate U N hU hN q) P = 0) :
    ∃ Q : L, (2 : ℕ) • Q = P := by
  let T := multipleInto U N hU P
  have he : residuePair ρ (extendCoordinate U N hU hN p)
      (extendCoordinate U N hU hN q) (T : L) = 0 := by
    change residuePair _ _ _ (N • P) = 0
    rw [map_nsmul, hP, nsmul_zero]
  change (ρ (extendCoordinate U N hU hN p (T : L)), ρ (extendCoordinate U N hU hN q (T : L))) = 0 at he
  rw [extendCoordinate_apply, extendCoordinate_apply] at he
  exact half_of_odd_multiple hn (hker T he)

end Subgroup

section Concrete

open NumberField ElevenAffineRing ElevenSelmerUnits ElevenGoodReduction ElevenDyadicCompletion
  ElevenCurveLocalization ElevenDyadicMatrix ElevenDiskKummer ElevenGeometricDescent

local notation "O₂" => ElevenDyadicCompletion.Ring
local notation "J₂" => ClassGroup (CoordinateRing (embed elevenCurveConstant))
local notation "W₂" => Fin 27 → ZMod 2
local notation "OK" => 𝓞 ElevenRealField

/-- Apply the local branch Kummer map and then the supplied dyadic characters. -/
noncomputable def localCharacter (χ : SquareClass LocalBranchField →* Multiplicative W₂) :
    Additive J₂ →+ W₂ := MonoidHom.toAdditiveLeft (χ.comp elevenLocalKummer)

theorem twice_localCharacter (χ : SquareClass LocalBranchField →* Multiplicative W₂)
    (P : Additive J₂) : (2 : ℕ) • localCharacter χ P = 0 := by
  ext i
  change (2 : ℕ) • (localCharacter χ P i) = 0
  simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]

/-- Local inputs for assigning characters to all dyadic halves. These are hypotheses on
actual additive local ideal-class coordinates and on two sample classes. -/
structure LocalLogSamples (χ : SquareClass LocalBranchField →* Multiplicative W₂) where
  p : Additive J₂ →+ O₂
  q : Additive J₂ →+ O₂
  kernel : ∀ P, residuePair reduction p q P = 0 →
    ∃ Q : Additive J₂, (2 : ℕ) • Q = P
  sampleA : Additive J₂
  sampleB : Additive J₂
  residueA : residuePair reduction p q sampleA = (residuePi, residuePi^2)
  residueB : residuePair reduction p q sampleB = (residuePi, 0)
  characterA : localCharacter χ sampleA = targetA
  characterB : localCharacter χ sampleB = targetB

/-- Build the sample and kernel data from logarithms defined on a reduction subgroup
whose quotient is killed by an odd integer. -/
noncomputable def LocalLogSamples.ofSubgroup {χ : SquareClass LocalBranchField →* Multiplicative W₂}
    (U : AddSubgroup (Additive J₂)) (N : ℕ) (hn : Odd N) (hU : ∀ P, N • P ∈ U)
    (p q : U →+ O₂)
    (hker : ∀ P : U, residuePair reduction p q P = 0 →
      ∃ Q : Additive J₂, (2 : ℕ) • Q = (P : Additive J₂))
    (PA PB : U) (hA : residuePair reduction p q PA = (residuePi, residuePi^2))
    (hB : residuePair reduction p q PB = (residuePi, 0))
    (a : localCharacter χ PA = targetA) (b : localCharacter χ PB = targetB) :
    LocalLogSamples χ where
  p := extendCoordinate U N hU (odd_nat_isUnit N hn) p
  q := extendCoordinate U N hU (odd_nat_isUnit N hn) q
  kernel := extended_kernel U N hU hn (odd_nat_isUnit N hn) reduction p q hker
  sampleA := PA
  sampleB := PB
  residueA := by simpa only [residuePair, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply,
    extendCoordinate_apply] using hA
  residueB := by simpa only [residuePair, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply,
    extendCoordinate_apply] using hB
  characterA := a
  characterB := b

/-- On the actual disk the two geometric logarithm coordinates, divided by two, must agree
with the normalized primitives on the formal branch. The two powers of two in this
formula use m−1 because the primitives in B36 were divided by 2^m. -/
def IdentifiesDiskIntegrals (p q : Additive J₂ →+ O₂) : Prop :=
  ∀ (v : ElevenRealField) (z : ℚ), ¬ 2 ∣ z.den → z ≠ 0 →
    ∀ h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = v^5-1,
    ∀ (m : ℕ) (u : O₂), 1 ≤ m → reduction u = 1 →
      2*(z : LocalField) = 2^m * algebraMap O₂ LocalField u →
    ∀ (x g : PowerSeries O₂) (L₁ L₂ : O₂),
      PowerSeries.constantCoeff x = 1 →
      x^5 = 1 + PowerSeries.C (algebraMap OK O₂ (2-elevenRealTrace)) *
        (PowerSeries.X + PowerSeries.X^2) → x*g = 1 →
      IsDyadicIntegral m u (fun n => coefficient * PowerSeries.coeff n (g^4)) L₁ →
      IsDyadicIntegral m u (fun n => coefficient * PowerSeries.coeff n (g^3-g^4)) L₂ →
      p (Additive.ofMul (elevenLocalize (diskDivisor v z h))) = 2^(m-1)*L₁ ∧
      q (Additive.ofMul (elevenLocalize (diskDivisor v z h))) = 2^(m-1)*L₂

variable {χ : SquareClass LocalBranchField →* Multiplicative W₂}

/-- The zero-fibre condition and the two actual samples determine the three labels. -/
theorem LocalLogSamples.exists_disk_encoding (H : LocalLogSamples χ) :
    ∃ e : ResidueField × ResidueField → W₂, e 0 = 0 ∧
      (∀ P : Additive J₂, localCharacter χ P = e (residuePair reduction H.p H.q P)) ∧
      e (residuePi, residuePi^2) = targetA ∧ e (residuePi, 0) = targetB := by
  obtain ⟨e, h0, hc, hA, hB⟩ := exists_encoding_with_samples (residuePair reduction H.p H.q)
    (localCharacter χ) (twice_localCharacter χ) H.kernel H.sampleA H.sampleB
  rw [H.residueA, H.characterA] at hA
  rw [H.residueB, H.characterB] at hB
  exact ⟨e, h0, hc, hA, hB⟩

/-- The exact two local premises required by geometric descent, with the depth bound
obtained by applying the first logarithm coordinate to every potential half. -/
theorem LocalLogSamples.halves_and_depth (H : LocalLogSamples χ) (D : J₂)
    {m : ℕ} (hm : 1 ≤ m) {L₁ L₂ : O₂}
    (hp : H.p (Additive.ofMul D) = 2^(m-1)*L₁)
    (hq : H.q (Additive.ofMul D) = 2^(m-1)*L₂)
    (r₁ : reduction L₁ = residuePi) (r₂ : reduction L₂ = if m=1 then residuePi^2 else 0) :
    HalvesListed χ D ∧ FiniteHalvingDepth D := by
  have half (n : ℕ) (P : J₂) (hP : P^(2^n : ℕ) = D) :
      n ≤ m-1 ∧ (χ (elevenLocalKummer P)).toAdd =
        if n=m-1 then (if m=1 then targetA else targetB) else 0 := by
    have hh := half_character_and_bound reduction H.p H.q (localCharacter χ) (twice_localCharacter χ)
      H.kernel residuePi_ne_zero H.sampleA H.sampleB H.residueA H.residueB hp hq r₁ r₂
      (P := Additive.ofMul P) hP
    rw [H.characterA, H.characterB] at hh
    exact hh
  constructor
  · intro n P hP
    rw [(half n P hP).2]
    split_ifs <;> simp
  · refine ⟨m, fun P hP => ?_⟩
    have hn := (half m P hP).1
    omega

/-- B36 supplies the convergent integrals and their residues at a nonzero rational disk
parameter. The geometric identification is the remaining hypothesis on their values. -/
theorem LocalLogSamples.disk_conditions (H : LocalLogSamples χ) (hlog : IdentifiesDiskIntegrals H.p H.q)
    (v : ElevenRealField) (z : ℚ) (hd : ¬ 2 ∣ z.den)
    (h : (2-realTraceElement) * (2*(z : ElevenRealField)) * (2*(z : ElevenRealField)+1) = v^5-1)
    (hz : z ≠ 0) :
    HalvesListed χ (elevenLocalize (diskDivisor v z h)) ∧
      FiniteHalvingDepth (elevenLocalize (diskDivisor v z h)) := by
  obtain ⟨m, u, hm, hu, hw⟩ := rational_disk_parameter hz hd
  obtain ⟨x, g, L₁, L₂, hx, hc, hg, h₁, h₂, r₁, r₂, _⟩ := disk_integrals hm hu
  obtain ⟨hp, hq⟩ := hlog v z hd hz h m u hm hu hw x g L₁ L₂ hx hc hg h₁ h₂
  exact H.halves_and_depth _ hm hp hq r₁ r₂

/-- The residual divisibility with its remaining class-number, character-column,
local logarithm and sample assumptions explicit. -/
theorem eleven_residual_of_log_characters (H : LocalLogSamples χ) (hlog : IdentifiesDiskIntegrals H.p H.q)
    (hcols : ∀ j, (restrictedCharacters χ (ElevenCharacterTable.classRepresentative j)).toAdd =
      fun i ↦ localization i j) (hcl : classNumber ElevenSelmerField = 1)
    (a b c : ℤ) (h : a*b*c ≠ 0 ∧ Int.gcd (Int.gcd a b) c = 1 ∧ a^11+b^11 = c^5)
    (h10 : (10 : ℤ) ∣ a*b) : (11 : ℤ) ∣ a+b :=
  eleven_residual_of_geometric_descent χ hcols hcl (H.disk_conditions hlog) a b c h h10

end Concrete

end Proofs.Beal.ElevenLogCharacters
