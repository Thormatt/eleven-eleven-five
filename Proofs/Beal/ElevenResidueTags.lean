module

public import Proofs.Beal.ElevenArchiveFamily

/-! # Degree-one residue tags

At a prime p not dividing 14080, every root r of F modulo p gives a ring
homomorphism from the integer ring onto ZMod p sending the generator b to r.
Its kernel is a prime of absolute norm p. A witness of norm ±p whose
numerator vanishes at r generates exactly this prime. Distinct roots give
distinct primes, and every prime of norm p arises from a root.
-/

@[expose] public section

namespace Proofs.Beal.ElevenResidueTags

open Polynomial NumberField IsDedekindDomain ElevenWitnessCoverage
open scoped NumberField

/-! ## An abstract residue map

The ring S contains β, and D·S lies in the image of ℤ[X] under evaluation at β.
If every relation g(β) = 0 also gives g(r) = 0, evaluation at r extends to S. -/

section Abstract

variable {S : Type*} [CommRing S] {p : ℕ} [Fact p.Prime]

/-- The residue of x: choose q with q(β) = D·x and take q(r)/D. -/
noncomputable def residueFun (β : S) (r : ZMod p) (D : ℤ)
    (hcl : ∀ x : S, ∃ q : ℤ[X], aeval β q = (D : S) * x) (x : S) : ZMod p :=
  aeval r (hcl x).choose / D

/-- The master identity: any representation g(β) = e·x evaluates to e times the residue. -/
theorem residueFun_spec (β : S) (r : ZMod p) (D : ℤ) (hD : (D : ZMod p) ≠ 0)
    (hcl : ∀ x : S, ∃ q : ℤ[X], aeval β q = (D : S) * x)
    (hker : ∀ g : ℤ[X], aeval β g = 0 → aeval r g = 0)
    {g : ℤ[X]} {e : ℤ} {x : S} (h : aeval β g = (e : S) * x) :
    aeval r g = (e : ZMod p) * residueFun β r D hcl x := by
  have hq := (hcl x).choose_spec
  have h0 : aeval β (C D * g - C e * (hcl x).choose) = 0 := by
    simp only [map_sub, map_mul, eq_intCast, map_intCast, h, hq]
    ring
  have h1 := hker _ h0
  simp only [map_sub, map_mul, eq_intCast, map_intCast, sub_eq_zero] at h1
  unfold residueFun
  rw [mul_div_assoc', eq_div_iff hD, mul_comm, h1]

/-- The residue map as a ring homomorphism. -/
noncomputable def residueHom (β : S) (r : ZMod p) (D : ℤ) (hD : (D : ZMod p) ≠ 0)
    (hcl : ∀ x : S, ∃ q : ℤ[X], aeval β q = (D : S) * x)
    (hker : ∀ g : ℤ[X], aeval β g = 0 → aeval r g = 0) : S →+* ZMod p where
  toFun := residueFun β r D hcl
  map_one' := by
    have h := residueFun_spec β r D hD hcl hker (g := C D) (e := D) (x := 1)
      (by simp)
    simp only [eq_intCast, map_intCast] at h
    exact (mul_eq_left₀ hD).mp h.symm
  map_zero' := by
    have h := residueFun_spec β r D hD hcl hker (g := 0) (e := 1) (x := 0) (by simp)
    simpa using h.symm
  map_add' x y := by
    obtain ⟨qx, hx⟩ := hcl x
    obtain ⟨qy, hy⟩ := hcl y
    have h1 := residueFun_spec β r D hD hcl hker hx
    have h2 := residueFun_spec β r D hD hcl hker hy
    have h3 := residueFun_spec β r D hD hcl hker (g := qx + qy) (e := D) (x := x + y)
      (by rw [map_add, hx, hy, mul_add])
    rw [map_add, h1, h2, ← mul_add] at h3
    exact (mul_left_cancel₀ hD h3).symm
  map_mul' x y := by
    obtain ⟨qx, hx⟩ := hcl x
    obtain ⟨qy, hy⟩ := hcl y
    have h1 := residueFun_spec β r D hD hcl hker hx
    have h2 := residueFun_spec β r D hD hcl hker hy
    have h3 := residueFun_spec β r D hD hcl hker (g := qx * qy) (e := D * D) (x := x * y)
      (by rw [map_mul, hx, hy]; push_cast; ring)
    rw [map_mul, h1, h2] at h3
    have hDD : ((D * D : ℤ) : ZMod p) ≠ 0 := by push_cast; exact mul_ne_zero hD hD
    apply mul_left_cancel₀ hDD
    rw [← h3]
    push_cast
    ring

theorem residueHom_spec (β : S) (r : ZMod p) (D : ℤ) (hD : (D : ZMod p) ≠ 0)
    (hcl : ∀ x : S, ∃ q : ℤ[X], aeval β q = (D : S) * x)
    (hker : ∀ g : ℤ[X], aeval β g = 0 → aeval r g = 0)
    {g : ℤ[X]} {e : ℤ} {x : S} (h : aeval β g = (e : S) * x) :
    aeval r g = (e : ZMod p) * residueHom β r D hD hcl hker x :=
  residueFun_spec β r D hD hcl hker h

/-- Any ring homomorphism to ZMod p with the same value at β agrees with the residue map. -/
theorem eq_residueHom (β : S) (r : ZMod p) (D : ℤ) (hD : (D : ZMod p) ≠ 0)
    (hcl : ∀ x : S, ∃ q : ℤ[X], aeval β q = (D : S) * x)
    (hker : ∀ g : ℤ[X], aeval β g = 0 → aeval r g = 0)
    (ψ : S →+* ZMod p) (hψ : ψ β = r) : ψ = residueHom β r D hD hcl hker := by
  ext x
  obtain ⟨q, hq⟩ := hcl x
  have h1 := residueHom_spec β r D hD hcl hker hq
  have h2 : ψ (aeval β q) = aeval r q := by
    rw [← hψ]
    exact (Polynomial.aeval_algHom_apply ψ.toIntAlgHom β q).symm
  rw [hq, map_mul, map_intCast, h1] at h2
  exact mul_left_cancel₀ hD h2

end Abstract

/-! ## The degree-25 field -/

local notation "L" => ElevenSelmerField
local notation "O" => 𝓞 ElevenSelmerField

theorem aeval_integral_coe (g : ℤ[X]) :
    ((aeval elevenSelmerIntegral g : O) : L) = aeval elevenSelmerGenerator g := by
  have h := Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := algebraMap O L)
    (Subsingleton.elim _ _) g elevenSelmerIntegral
  rw [Polynomial.map_id] at h
  exact h

theorem aeval_integral_F : aeval elevenSelmerIntegral elevenIntegralPolynomial = 0 := by
  rw [← ElevenArchiveNorm.minpolyCoeffs_eq]
  exact ElevenArchiveNorm.minpolyCoeffs_aeval

/-- The discriminant D of the power basis multiplies the integer ring into ℤ[b]. -/
theorem eleven_clear (D : ℤ) (hD : (D : ℚ) = Algebra.discr ℚ elevenAbsolutePowerBasis.basis)
    (x : O) : ∃ q : ℤ[X], aeval elevenSelmerIntegral q = (D : O) * x := by
  have hB : IsIntegral ℤ elevenAbsolutePowerBasis.gen := by
    rw [elevenAbsolutePowerBasis_gen]
    exact elevenSelmerIntegral.property
  have hc := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hB (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval, ← hD, Algebra.smul_def, map_intCast,
    elevenAbsolutePowerBasis_gen] at hc
  obtain ⟨q, hq⟩ := hc
  refine ⟨q, RingOfIntegers.ext ?_⟩
  rw [aeval_integral_coe]
  change aeval elevenSelmerGenerator q = _ at hq
  rw [hq]
  push_cast
  rfl

/-- A relation satisfied by b is satisfied by every root of F modulo p. -/
theorem eleven_vanish {p : ℕ} {r : ZMod p} (hr : aeval r elevenIntegralPolynomial = 0)
    (g : ℤ[X]) (hg : aeval elevenSelmerIntegral g = 0) : aeval r g = 0 := by
  have hb : IsIntegral ℤ elevenSelmerGenerator := elevenSelmerIntegral.property
  have hL : aeval elevenSelmerGenerator g = 0 := by
    rw [← aeval_integral_coe, hg]
    rfl
  have hm := minpoly.isIntegrallyClosed_dvd hb hL
  rw [elevenSelmerGenerator_minpoly_int] at hm
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hm hr

variable {p : ℕ} [Fact p.Prime]

/-- The residue homomorphism at a root r of F modulo a good prime p. -/
noncomputable def tagHom (hp : (14080 : ZMod p) ≠ 0) (r : ZMod p)
    (hr : aeval r elevenIntegralPolynomial = 0) : O →+* ZMod p :=
  residueHom elevenSelmerIntegral r (eleven_power_basis_good_prime hp).choose
    (eleven_power_basis_good_prime hp).choose_spec.2
    (eleven_clear _ (eleven_power_basis_good_prime hp).choose_spec.1) (eleven_vanish hr)

/-- Evaluating a cleared numerator at r computes the residue of the integral element. -/
theorem tagHom_spec (hp : (14080 : ZMod p) ≠ 0) (r : ZMod p)
    (hr : aeval r elevenIntegralPolynomial = 0) {g : ℤ[X]} {e : ℤ} {x : O}
    (h : aeval elevenSelmerIntegral g = (e : O) * x) :
    aeval r g = (e : ZMod p) * tagHom hp r hr x :=
  residueHom_spec _ _ _ _ _ _ h

@[simp] theorem tagHom_gen (hp : (14080 : ZMod p) ≠ 0) (r : ZMod p)
    (hr : aeval r elevenIntegralPolynomial = 0) : tagHom hp r hr elevenSelmerIntegral = r := by
  have h := tagHom_spec hp r hr (g := X) (e := 1) (x := elevenSelmerIntegral) (by simp)
  simpa using h.symm

/-- Every ring homomorphism to ZMod p is the tag homomorphism at the image of b. -/
theorem eq_tagHom (hp : (14080 : ZMod p) ≠ 0) (ψ : O →+* ZMod p) :
    ∃ hr : aeval (ψ elevenSelmerIntegral) elevenIntegralPolynomial = 0,
      ψ = tagHom hp (ψ elevenSelmerIntegral) hr := by
  have hr : aeval (ψ elevenSelmerIntegral) elevenIntegralPolynomial = 0 := by
    refine (Polynomial.aeval_algHom_apply ψ.toIntAlgHom elevenSelmerIntegral
      elevenIntegralPolynomial).trans ?_
    change ψ (aeval elevenSelmerIntegral elevenIntegralPolynomial) = 0
    rw [aeval_integral_F, map_zero]
  exact ⟨hr, eq_residueHom _ _ _ _ _ _ ψ rfl⟩

theorem tagHom_surjective (hp : (14080 : ZMod p) ≠ 0) (r : ZMod p)
    (hr : aeval r elevenIntegralPolynomial = 0) : Function.Surjective (tagHom hp r hr) :=
  fun y => ⟨(y.val : O), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- The tag prime 𝔭_{p,r}. It is the unit ideal when r is not a root. -/
noncomputable def tagIdeal (hp : (14080 : ZMod p) ≠ 0) (r : ZMod p) : Ideal O := by
  classical
  exact if hr : aeval r elevenIntegralPolynomial = 0 then RingHom.ker (tagHom hp r hr) else ⊤

theorem tagIdeal_eq (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) : tagIdeal hp r = RingHom.ker (tagHom hp r hr) := by
  simp [tagIdeal, hr]

theorem tagIdeal_isMaximal (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) : (tagIdeal hp r).IsMaximal := by
  rw [tagIdeal_eq hp hr]
  exact RingHom.ker_isMaximal_of_surjective _ (tagHom_surjective hp r hr)

theorem absNorm_tagIdeal (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) : (tagIdeal hp r).absNorm = p := by
  rw [tagIdeal_eq hp hr, Ideal.absNorm_eq_natCard,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (tagHom_surjective hp r hr)).toEquiv,
    Nat.card_zmod]

/-- The tag prime as a point of the height-one spectrum. -/
noncomputable def tagPrime (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) : HeightOneSpectrum O where
  asIdeal := tagIdeal hp r
  isPrime := (tagIdeal_isMaximal hp hr).isPrime
  ne_bot h := by
    have hn := absNorm_tagIdeal hp hr
    rw [h, Ideal.absNorm_bot] at hn
    exact (Fact.out : p.Prime).ne_zero hn.symm

/-- **Tag lemma.** A cleared witness of norm ±p whose numerator vanishes at r generates 𝔭_{p,r}. -/
theorem span_eq_tagIdeal (hp : (14080 : ZMod p) ≠ 0) {r : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) {a : O} {g : ℤ[X]} {d : ℤ}
    (hd : (d : ZMod p) ≠ 0) (hnum : aeval elevenSelmerIntegral g = (d : O) * a)
    (hg : aeval r g = 0) (hnorm : (Algebra.norm ℤ a).natAbs = p) :
    Ideal.span {a} = tagIdeal hp r := by
  have ha : a ∈ tagIdeal hp r := by
    rw [tagIdeal_eq hp hr, RingHom.mem_ker]
    have h := tagHom_spec hp r hr hnum
    rw [hg] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd
  refine span_eq_of_mem_of_norm_le (tagPrime hp hr) ha ?_ ?_
  · rw [hnorm]
    exact (Fact.out : p.Prime).pos
  · change _ ≤ (tagIdeal hp r).absNorm
    rw [hnorm, absNorm_tagIdeal hp hr]

/-- **Distinctness.** Distinct roots give distinct tag primes. -/
theorem tagIdeal_injective (hp : (14080 : ZMod p) ≠ 0) {r r' : ZMod p}
    (hr : aeval r elevenIntegralPolynomial = 0) (hr' : aeval r' elevenIntegralPolynomial = 0)
    (h : tagIdeal hp r = tagIdeal hp r') : r = r' := by
  have hmem : elevenSelmerIntegral - (r.val : O) ∈ tagIdeal hp r := by
    rw [tagIdeal_eq hp hr, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      tagHom_gen, sub_self]
  rw [h, tagIdeal_eq hp hr', RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
    tagHom_gen, sub_eq_zero] at hmem
  exact hmem.symm

/-- **Coverage.** Every ideal of absolute norm p is a tag prime at some root of F modulo p. -/
theorem exists_tag_of_absNorm (hp : (14080 : ZMod p) ≠ 0) (P : Ideal O)
    (hP : P.absNorm = p) :
    ∃ r : ZMod p, aeval r elevenIntegralPolynomial = 0 ∧ P = tagIdeal hp r := by
  classical
  have hpp : p.Prime := Fact.out
  let Q := O ⧸ P
  have hcard : Nat.card Q = p := (Ideal.absNorm_eq_natCard P).symm.trans hP
  have : Finite Q := Nat.finite_of_card_ne_zero (hcard ▸ hpp.ne_zero)
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hpp.one_lt)
  have hchar : ((p : ℕ) : Q) = 0 := by
    rw [← hP, ← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem P)
  have : CharP Q p := (CharP.charP_iff_prime_eq_zero hpp).mpr hchar
  let φ : ZMod p →+* Q := ZMod.castHom (dvd_refl p) Q
  have hbij : Function.Bijective φ :=
    φ.injective.bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  let e : ZMod p ≃+* Q := RingEquiv.ofBijective φ hbij
  let ψ : O →+* ZMod p := e.symm.toRingHom.comp (Ideal.Quotient.mk P)
  obtain ⟨hr, hψ⟩ := eq_tagHom hp ψ
  refine ⟨_, hr, ?_⟩
  rw [tagIdeal_eq hp hr, ← hψ]
  ext x
  rw [RingHom.mem_ker]
  change x ∈ P ↔ e.symm (Ideal.Quotient.mk P x) = 0
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-! ## Computable checks for archive witnesses -/

/-- Horner evaluation of an ascending integer coefficient list modulo p. -/
def hornerMod (p : ℕ) (r : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => (c + r * hornerMod p r cs) % p

theorem hornerMod_cast (p : ℕ) (r : ℤ) (cs : List ℤ) :
    ((hornerMod p r cs : ℤ) : ZMod p) = aeval (r : ZMod p) (ofCoeffList cs) := by
  induction cs with
  | nil => simp [hornerMod]
  | cons c cs ih =>
    rw [hornerMod, ZMod.intCast_mod, ofCoeffList_cons]
    simp [ih]

/-- r is a root of F modulo p. -/
def rootChecked (p : ℕ) (r : ℤ) : Bool :=
  decide (hornerMod p r ElevenDenseWitness.minpolyCoeffs = 0)

theorem rootChecked_sound {p : ℕ} {r : ℤ} (h : rootChecked p r = true) :
    aeval (r : ZMod p) elevenIntegralPolynomial = 0 := by
  rw [← ElevenArchiveNorm.minpolyCoeffs_eq, ← hornerMod_cast, of_decide_eq_true h, Int.cast_zero]

/-- The witness has a checked norm ±p, a denominator prime to p, and its numerator vanishes at r. -/
def tagChecked (p : ℕ) (r : ℤ) (w : ElevenArchiveFamily.Witness) : Bool :=
  ElevenArchiveFamily.normChecked w &&
    decide (¬ (p : ℤ) ∣ w.d ∧ w.norm.natAbs = p ∧ hornerMod p r w.numerator = 0)

theorem tagChecked_span (hp : (14080 : ZMod p) ≠ 0) {r : ℤ} (hr : rootChecked p r = true)
    {w : ElevenArchiveFamily.Witness} (h : tagChecked p r w = true) :
    Ideal.span {w.element} = tagIdeal hp (r : ZMod p) := by
  simp only [tagChecked, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hd, hnorm, hg⟩ := h
  obtain ⟨hnum, hN⟩ := ElevenArchiveFamily.normChecked_sound hn
  refine span_eq_tagIdeal hp (rootChecked_sound hr)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd) hnum ?_ (by rw [hN, hnorm])
  rw [← hornerMod_cast, hg, Int.cast_zero]

/-- The ascending coefficient list of X − r. -/
def linearCoeffs (r : ℤ) : List ℤ := [-r, 1]

/-- **Coverage by tags.** A residue certificate for the linear polynomials X − r, r ∈ rs,
shows that every ideal of norm p is a tag prime at one of the listed roots. -/
theorem tag_cover_of_cert (hp : (14080 : ZMod p) ≠ 0) (rs : List ℤ)
    (cert : ElevenResidueCertificate.Certificate)
    (h : ElevenResidueCertificate.verify p p ElevenDenseWitness.minpolyCoeffs
      (rs.map linearCoeffs) cert = true) (P : Ideal O) (hP : P.absNorm = p) :
    ∃ r ∈ rs, P = tagIdeal hp (r : ZMod p) := by
  classical
  obtain ⟨r0, hr0, rfl⟩ := exists_tag_of_absNorm hp P hP
  have hc := ElevenResidueCertificate.verify_sound h
  rw [List.map_map] at hc
  have hF : (modPrime p (ofCoeffList ElevenDenseWitness.minpolyCoeffs)).eval₂
      (RingHom.id (ZMod p)) r0 = 0 := by
    rw [ElevenArchiveNorm.minpolyCoeffs_eq, modPrime, eval₂_map, RingHom.id_comp]
    exact hr0
  have hcov : GCDMonoid.gcd (modPrime p (ofCoeffList ElevenDenseWitness.minpolyCoeffs)) (X^p - X) ∣
      ∏ i : Fin rs.length, modPrime p (ofCoeffList (linearCoeffs rs[i.val])) := by
    rw [Fin.prod_univ_fun_getElem rs (fun r => modPrime p (ofCoeffList (linearCoeffs r)))]
    simpa only [Function.comp_def] using hc
  obtain ⟨i, -, hi⟩ := exists_vanishing_witness (RingHom.id (ZMod p)) r0
    (modPrime p (ofCoeffList ElevenDenseWitness.minpolyCoeffs)) p
    (Finset.univ : Finset (Fin rs.length))
    (fun i => modPrime p (ofCoeffList (linearCoeffs rs[i.val]))) hF (ZMod.pow_card r0) hcov
  simp [linearCoeffs, modPrime, ofCoeffList_cons] at hi
  have he : r0 = (rs[i.val] : ZMod p) := by linear_combination hi
  exact ⟨rs[i.val], List.getElem_mem _, congrArg (tagIdeal hp) he⟩

/-- Every tag is a checked root with a checked witness, and the linear certificate covers. -/
def familyChecked (p : ℕ) (tags : List (ℤ × ElevenArchiveFamily.Witness))
    (cert : ElevenResidueCertificate.Certificate) : Bool :=
  tags.all (fun t => rootChecked p t.1 && tagChecked p t.1 t.2) &&
    ElevenResidueCertificate.verify p p ElevenDenseWitness.minpolyCoeffs
      (tags.map (fun t => linearCoeffs t.1)) cert

theorem familyChecked_span (hp : (14080 : ZMod p) ≠ 0)
    {tags : List (ℤ × ElevenArchiveFamily.Witness)} {cert : ElevenResidueCertificate.Certificate}
    (h : familyChecked p tags cert = true) {t : ℤ × ElevenArchiveFamily.Witness} (ht : t ∈ tags) :
    Ideal.span {t.2.element} = tagIdeal hp (t.1 : ZMod p) ∧
      aeval (t.1 : ZMod p) elevenIntegralPolynomial = 0 := by
  simp only [familyChecked, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h.1 t ht
  exact ⟨tagChecked_span hp h1 h2, rootChecked_sound h1⟩

/-- A checked family generates every ideal of absolute norm p. -/
theorem familyChecked_cover (hp : (14080 : ZMod p) ≠ 0)
    {tags : List (ℤ × ElevenArchiveFamily.Witness)} {cert : ElevenResidueCertificate.Certificate}
    (h : familyChecked p tags cert = true) (P : Ideal O) (hP : P.absNorm = p) :
    ∃ t ∈ tags, P = Ideal.span {t.2.element} := by
  have hv := h
  simp only [familyChecked, Bool.and_eq_true] at hv
  have hv2 : ElevenResidueCertificate.verify p p ElevenDenseWitness.minpolyCoeffs
      ((tags.map Prod.fst).map linearCoeffs) cert = true := by
    rw [List.map_map]
    exact hv.2
  obtain ⟨r, hr, rfl⟩ := tag_cover_of_cert hp _ cert hv2 P hP
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact ⟨t, ht, (familyChecked_span hp h ht).1.symm⟩

/-- In a checked family the witnesses with distinct roots generate distinct primes. -/
theorem familyChecked_ne (hp : (14080 : ZMod p) ≠ 0)
    {tags : List (ℤ × ElevenArchiveFamily.Witness)} {cert : ElevenResidueCertificate.Certificate}
    (h : familyChecked p tags cert = true) {s t : ℤ × ElevenArchiveFamily.Witness}
    (hs : s ∈ tags) (ht : t ∈ tags) (hne : (s.1 : ZMod p) ≠ (t.1 : ZMod p)) :
    Ideal.span {s.2.element} ≠ Ideal.span {t.2.element} := by
  intro heq
  obtain ⟨h1, r1⟩ := familyChecked_span hp h hs
  obtain ⟨h2, r2⟩ := familyChecked_span hp h ht
  exact hne (tagIdeal_injective hp r1 r2 (h1.symm.trans (heq.trans h2)))

/-! ## The five primes of norm 23 -/

-- Copied from the generated data in ElevenPrimeBatch100 (archive rows 10 to 14), where it is private.

def witness23r20 : ElevenArchiveFamily.Witness :=
  ⟨16, [592, 688, -544, -80, 272, 216, 272, -224, -32, 120, -628, -736, 584, 88, -300, -136, -166, 136, 20, -72, 132, 156, -125, -19, 65], 23, [
    ⟨4225, 1, [19, 65], [123952, -51552, -34384, 36880, 32, 45816, -19208, -13424, 15168, -200, -131068, 54804, 36744, -39632, -20, -28616, 11994, 8206, -9220, 68, 27522, -11544, -7765, 8486]⟩,
    ⟨72012196, 4225, [343491, 551590], [12976, -264768, 253616, 127088, -181376, -47432, 216200, -218880, -26016, 81336, -21932, 111276, -188272, -75104, 62444, 11056, -68534, 85018, 19144, -29012, 3442, 4332, 7867]⟩,
    ⟨61889689, -144024392, [-97848607, 66759362], [-62080, 208048, -280256, 15368, 182120, -71536, -160616, 254688, -90300, -67232, 108924, -109316, 163700, -19214, -77228, 33730, 46532, -93054, 30364, 28555, -27613, 3613]⟩,
    ⟨13053769, 61889689, [232882987, 28423471], [236336, -810192, 1012512, 97688, -730608, 175536, 682832, -930760, 217332, 311612, -383616, 384788, -605488, -18722, 312594, -89122, -205040, 346712, -67482, -127513, 91516]⟩,
    ⟨8375178256, -13053769, [-2066326839, 330647308], [2419504, 752752, -986272, 323224, 1278384, -395408, -591856, 1223672, -42412, -685780, -1267696, -490156, 562944, -45698, -407046, 384470, 344568, -373256, -17210, 154559]⟩,
    ⟨23888484481, 16750356512, [-18133291407, 14144621444], [2956312, -2383672, -259360, 1322072, 69032, -1257228, 666996, 497084, -769280, -262180, -1340354, 1088630, 159812, -551542, 43742, 632836, -244062, -200576, 200321]⟩,
    ⟨40128503041, -47776968962, [27553301574, 30961413439], [-327248, -91116, -865908, 322892, -177164, -348208, 67034, -308866, -85896, -73730, 121860, 170905, 324817, -176131, 9688, 70386, -20056, 39667]⟩,
    ⟨1573470889, -40128503041, [-3938610216, 7946133107], [-83800, 37608, 77116, -254996, 78620, 48392, -101684, 24098, -22566, 508, 25996, -35330, -4305, 103233, -37543, -29804, 25476]⟩,
    ⟨162256644, 1573470889, [167822153, 252639123], [-24808, 48, -103556, 48112, 14288, -53692, 9988, -18094, -10320, -4034, 9712, 17218, 39627, -28482, -11572, 16465]⟩,
    ⟨271096225, -40564161, [-195914588, 419462340], [679864, -508104, -14732, 400964, -96924, 83656, 76116, 29622, 13550, -90628, -262356, 253386, 15429, -142589, 12271]⟩,
    ⟨150577441, 1084384900, [2205727873, 202042015], [-1386344, 906860, 110256, -806168, 124428, -159560, -169026, -76948, -34514, 181260, 551888, -464135, -73092, 283208]⟩,
    ⟨20051692816, -150577441, [-9871358395, 868811342], [349816, 212076, -33768, 91368, 98348, 38080, 24134, 124576, 14254, -13440, -197384, -130755, 59066]⟩,
    ⟨872198089, 1253230801, [8178402492, 4181990932], [-3247688, -1920164, -410592, -1044632, -860100, -687736, -402202, -947052, -532746, 166292, 1717040, 1188933]⟩,
    ⟨1413561678489, 27910338848, [-256877619055, 70225516578], [-12173692, 1239896, -657840, -3953884, -306684, -2236970, -749012, -1395030, -1798416, 2190256, 5387851]⟩,
    ⟨29028938398201, 5654246713956, [6647088044192, 6405793852983], [-2362354, 2476040, -2739330, 30286, 424200, -553629, 1349927, -2373616, 959536, 316353]⟩,
    ⟨100079220609, 29028938398201, [-4476942940768, 1704462827403], [-406300, 524846, -570120, 151882, 62586, -118002, 238115, -450139, 281152]⟩,
    ⟨79046447104, -100079220609, [412178288539, 88943278656], [192524, -155174, 282024, 94926, 57694, 6906, -190415, 232487]⟩,
    ⟨54050205169, 79046447104, [-51115907613, 65364185024], [-153322, 99334, -79148, -67970, 1608, -123929, 33974]⟩,
    ⟨1154232676, 54050205169, [22342722213, 7898513338], [67490, -21970, 24224, 41690, 10500, 51141]⟩,
    ⟨871800627, 4616930704, [-2231526663, 579154778], [3669, -328, -481, 4277, 149]⟩,
    ⟨22201, 290600209, [-217165557, 7620009], [2747, -343, -349, 3212]⟩,
    ⟨10316944, 66603, [13789725, 478588], [-413, 469, 215]⟩,
    ⟨46225, 10316944, [-1581463, 690580], [-51, 98]⟩,
    ⟨9604, -1063175, [56927, 21070], [1]⟩
  ]⟩

def witness23r21 : ElevenArchiveFamily.Witness :=
  ⟨16, [0, -16, 0, 0, 0, -8, -8, -8, -8, 8, -4, 8, 4, -4, 4, 4, 4, 4, 4, 0, 2, 0, 0, 1], 23, [
    ⟨1, -2, [0, 0, 1], [-16, 0, 0, -8, 0, -8, 0, -4, -4, -4, 12, 4, -2, 4, 2, 4, 2, 2, 2, 2, -1, 0, 1]⟩,
    ⟨1, 1, [0, 1], [0, 0, 0, 0, 8, -8, 0, -8, -4, 12, 0, -4, 0, -2, 0, 2, 0, 2, 2, -2, 0, 1]⟩,
    ⟨1, 1, [0, 1], [-16, 0, 0, -8, 0, -16, 8, -4, 4, 0, 0, 4, 2, 4, 4, 4, 0, 2, 0, 0, 1]⟩,
    ⟨1, -2, [0, 1], [0, -8, 0, 0, -8, 4, -8, 8, 0, -4, 0, 2, 2, 2, 2, 1, 2, -1, 0, 1]⟩,
    ⟨1, 1, [0, 1], [-16, 0, 8, -8, 0, -8, 4, 4, -4, 0, 4, 4, 0, 2, 2, 2, -1, 0, 1]⟩,
    ⟨1, -1, [0, 1], [0, -8, 0, 8, 0, -4, 0, -4, 4, 0, 0, 2, 2, -2, 0, 1]⟩,
    ⟨1, 2, [0, 1, 0, 1], [-8, 0, 8, -4, 0, -4, 0, 2, 2, -2, 4, 0, -1, 0, 1]⟩,
    ⟨1, -1, [0, 1], [0, 0, 0, 0, -4, 4, -4, 4, -2, 2, -2, 2, -2, 1]⟩,
    ⟨1, 1, [2, 1], [-8, 0, 8, -4, 8, -8, 4, -2, 2, -4, 6, -2, 1]⟩,
    ⟨1, -2, [0, 1], [0, -4, 0, 4, 0, 2, -2, 0, 0, 0, -1, 2]⟩,
    ⟨4, 1, [-3, 2], [-32, -12, 40, -4, 24, -26, 6, -4, 8, -16, 21]⟩,
    ⟨441, -16, [11, 42], [-22, 18, -4, -8, 6, -10, -9, 13, -5, 10]⟩,
    ⟨20, -441, [-11, 42], [2, -2, 0, 0, -2, 2, -1, -1, 1]⟩,
    ⟨1, 4, [5, 10], [-8, 2, 4, -2, 4, 0, -6, 7]⟩,
    ⟨49, -5, [-1, 7], [-18, 8, 2, 6, 16, -14, 11]⟩,
    ⟨121, -98, [32, 77], [4, -14, 2, 6, 5, 8]⟩,
    ⟨64, 121, [-167, 88], [-4, -18, 14, 10, 11]⟩,
    ⟨121, -128, [-25, 88], [-3, 14, -17, 2]⟩,
    ⟨4, 121, [207, 22], [5, -24, 27]⟩,
    ⟨243, 4, [-137, 18], [-11, 6]⟩,
    ⟨4, 207, [17, 18], [1]⟩
  ]⟩

def witness23r4 : ElevenArchiveFamily.Witness :=
  ⟨16, [-32, -16, -16, 48, -64, -48, -16, 24, 32, 16, 28, 12, 4, -24, 32, 26, 16, -14, -18, -10, 3, 2, -2, -2, -2], 23, [
    ⟨2, 1, [1, -1], [96, -16, 0, -64, 112, 16, -32, -40, -8, 16, -76, 16, 8, 28, -56, -18, 10, 30, 4, -8, -1, 1, 4]⟩,
    ⟨32, -1, [-17, -12, -16], [-608, -368, -832, -192, 912, 944, -928, 40, 104, -48, 332, 0, 760, -60, -536, -302, 430, 106, -12, -72, -47, 59]⟩,
    ⟨3481, 32, [247, 236], [15136, 5584, 9136, 656, 6560, -12272, -3280, 2184, -1968, 1344, -10476, -708, -4996, -2096, -1512, 4326, -4, -726, -254, -226, 785]⟩,
    ⟨616225, -27848, [-23561, 46315], [648, 28592, 19968, 18888, -24640, 404, 2900, -8188, 2996, -3348, 3752, -16824, -13768, -5208, 9654, 508, -2317, -1738, -727, 1362]⟩,
    ⟨1855044, 616225, [262883, 1069170], [45288, 3488, -30624, -40728, -2512, 5636, -11812, 5036, 7004, 276, -27328, -1464, 20024, 19800, 366, -3944, 95, 2576, 2561]⟩,
    ⟨6558721, 1855044, [-5370359, 3488082], [133400, 26032, -24616, 6456, -17808, 22468, -34540, 7840, 21400, -24208, -66368, -12336, 12044, 1256, -2038, -10310, -501, 1134]⟩,
    ⟨428652, 6558721, [1401415, 968058], [-25544, -25024, -584, -408, 2688, -1804, 3292, 3752, -5272, 2032, 15968, 12336, 556, -752, 274, 2246, 1635]⟩,
    ⟨297025, -31752, [-374011, 206010], [-947008, -114488, 74792, -59376, 132276, -171488, 272624, -96176, -113744, 168314, 445936, 73692, -39178, 716, 10958, 71767]⟩,
    ⟨5150502289, -16039350, [143272352, 117339045], [-256596, 84928, 18056, 147792, -115976, 15160, 123558, -69492, -26692, 18848, 87091, -40704, 10608, -38739, 15135]⟩,
    ⟨76356075, 5150502289, [982010381, 362064515], [34884, 148, -8304, -30328, 13684, 2720, -20582, 3138, 8288, 778, -11319, 2731, 258, 6651]⟩,
    ⟨4915089, 25452025, [-29061991, 11184765], [-9720, 1240, -6060, -2440, 6556, 20, -836, -792, 2930, 886, 3552, 232, 1143]⟩,
    ⟨145161, -546121, [-138682, 844677], [-6804, -15388, 5664, -692, -9076, 9412, 5714, -1926, -4172, 4100, 3477, 4709]⟩,
    ⟨22174681, 1306449, [-2881723, 5382387], [-179988, 15136, -26968, -66276, 94108, 58492, -40362, -41232, 48464, 41270, 51067]⟩,
    ⟨2607838489, -133048086, [-16780471, 240474503], [156064, -25608, -80260, -26820, 46238, -21766, -1188, -30000, 1138, 2027]⟩,
    ⟨4108729, 5215676978, [25540044, 103512809], [-906, -2960, 880, 1672, 380, -765, 406, 138, 628]⟩,
    ⟨197192, -4108729, [217469, 636478], [-7538, 932, 3440, 1512, -1940, 1063, -40, 1510]⟩,
    ⟨114005, -49298, [11675, 47414], [310, -184, -324, -200, 116, 155, 74]⟩,
    ⟨2738, 22801, [-118505, 55870], [706, -1604, -820, -64, 860, 649]⟩,
    ⟨421201, 219040, [36955, 48026], [477, -238, -133, -194, 92]⟩,
    ⟨4232, 421201, [102513, 29854], [-109, 8, 41, 56]⟩,
    ⟨784, 529, [-3659, 1288], [-47, -32, 67]⟩,
    ⟨4489, 6272, [4539, 3752], [-44, 57]⟩,
    ⟨3249, -103247, [1124, 3819], [1]⟩
  ]⟩

def witness23r9 : ElevenArchiveFamily.Witness :=
  ⟨16, [16, 16, 16, 0, 0, -32, 0, -32, 0, 0, -12, 0, -12, 0, 0, 6, 0, 6, 0, 0, 1, 0, 1], -23, [
    ⟨1, 1, [0, -1, 0, 1], [32, 16, 16, 0, -16, 0, -32, 0, 0, 0, 0, -12, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1]⟩,
    ⟨1, 1, [0, 1], [16, -16, 0, -16, 0, -16, 0, 0, 0, 0, -12, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1]⟩,
    ⟨1, -16, [0, 1], [-2, 0, -2, 0, 0, 0, 1]⟩,
    ⟨1, 8, [0, 24, 12, 12, -4, 12, 4, 0, 2, 6, 2, 0, 0, 0, 1], [2, 4, 3, 7, 2, 4]⟩,
    ⟨8, -1, [-1, 2], [14, 0, 21, -1, 12]⟩,
    ⟨36, 1, [7, 12], [-26, -24, -39, 7]⟩,
    ⟨49, 288, [461, 84], [44, 46, 73]⟩,
    ⟨5329, -98, [-3169, 511], [-9, 47]⟩,
    ⟨2209, 122567, [2819, 3431], [1]⟩
  ]⟩

def witness23r10 : ElevenArchiveFamily.Witness :=
  ⟨16, [48, 0, -16, -32, 0, -8, 8, -16, 16, 0, -16, 8, 12, 24, 0, -2, -6, 2, -4, 0, 0, -1, 0, -1], 23, [
    ⟨1, 1, [1, 0, -1], [-16, 0, 64, 32, -16, -8, -8, 8, -8, -16, 0, -8, -28, -16, 12, 14, 6, -4, -2, 2, 2, 1]⟩,
    ⟨1, 2, [-3, 2, -1], [0, 16, 80, -32, -24, 16, -8, 8, -16, -12, 4, -16, -28, 12, 20, 0, -2, -4, 2, 3]⟩,
    ⟨27, -2, [22, 12, 9], [216, 176, 112, -232, 120, -4, 8, 4, -56, 24, -100, -98, -8, 108, 4, -15, -13, -2, 16]⟩,
    ⟨128, -27, [19, 24], [152, 240, -144, 88, -8, 28, 40, -28, 40, 24, -68, -82, 40, 12, 4, -7, -13, 6]⟩,
    ⟨9, 16, [49, 24], [-344, -864, 144, -184, -40, -76, -160, 28, -112, -120, 116, 298, -4, -36, -28, 7, 43]⟩,
    ⟨1849, -72, [-601, 258], [-1032, -184, -600, -208, -120, -228, 36, -88, 8, -16, 348, 34, 74, -22, 2, 21]⟩,
    ⟨441, 7396, [61, 903], [-12, 76, 36, 64, 24, 12, 18, -2, 4, -8, 6, -25, -5, -11, 1]⟩,
    ⟨1, 441, [233, 21], [4, -40, -24, -36, -16, -8, -10, 0, -2, 4, -2, 13, 4, 6]⟩,
    ⟨18, 1, [-35, 3], [-76, -44, -72, -36, -20, -16, -2, -6, 2, 2, 26, 11, 11]⟩,
    ⟨11, 9, [-2, 6], [-12, -8, -16, -4, 0, 0, -2, 0, 2, 4, 2, 1]⟩,
    ⟨1, 4, [-11, 11], [-52, 0, -40, 24, 6, -4, -6, 4, 6, 6, 1]⟩,
    ⟨1, 22, [-4, 1], [-10, 2, -8, 6, 0, -1, -1, 1, 1, 1]⟩,
    ⟨1, 1, [5, 1], [-2, 0, -2, 2, 0, 1]⟩,
    ⟨1, 2, [3, -1, -1, 1, 1], [-2, 0, -2, 0, 1]⟩,
    ⟨1, 2, [0, 1], [-1, 1, -1, 2]⟩,
    ⟨4, -1, [1, 2], [7, -1, 9]⟩,
    ⟨81, -4, [-7, 18], [8, 13]⟩,
    ⟨169, 1863, [-85, 117], [1]⟩
  ]⟩


instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem good23 : (14080 : ZMod 23) ≠ 0 := by decide

/-- F modulo 23 has exactly the roots 4, 9, 10, 20, 21. -/
theorem roots23 (r : ZMod 23) :
    aeval r elevenIntegralPolynomial = 0 ↔ r = 4 ∨ r = 9 ∨ r = 10 ∨ r = 20 ∨ r = 21 := by
  rw [elevenIntegralPolynomial_aeval]
  revert r
  decide +kernel

/-- Pairs of a tag root and its archive witness. -/
def tags23 : List (ℤ × ElevenArchiveFamily.Witness) :=
  [(20, witness23r20), (21, witness23r21), (4, witness23r4), (9, witness23r9), (10, witness23r10)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem tags23_checked :
    tags23.all (fun t => rootChecked 23 t.1 && tagChecked 23 t.1 t.2) = true := by
  decide +kernel

theorem tags23_span {t : ℤ × ElevenArchiveFamily.Witness} (ht : t ∈ tags23) :
    Ideal.span {t.2.element} = tagIdeal good23 (t.1 : ZMod 23) ∧
      aeval (t.1 : ZMod 23) elevenIntegralPolynomial = 0 := by
  have h := List.all_eq_true.mp tags23_checked t ht
  simp only [Bool.and_eq_true] at h
  exact ⟨tagChecked_span good23 h.1 h.2, rootChecked_sound h.1⟩

/-- Each of the five witnesses generates a maximal ideal of absolute norm 23. -/
theorem tags23_prime {t : ℤ × ElevenArchiveFamily.Witness} (ht : t ∈ tags23) :
    (Ideal.span {t.2.element}).IsMaximal ∧ (Ideal.span {t.2.element}).absNorm = 23 := by
  obtain ⟨h, hr⟩ := tags23_span ht
  rw [h]
  exact ⟨tagIdeal_isMaximal good23 hr, absNorm_tagIdeal good23 hr⟩

/-- The five principal primes are pairwise distinct. -/
theorem tags23_pairwise :
    tags23.Pairwise (fun s t => Ideal.span {s.2.element} ≠ Ideal.span {t.2.element}) := by
  have hroots : tags23.Pairwise (fun s t => (s.1 : ZMod 23) ≠ (t.1 : ZMod 23)) := by
    decide +kernel
  refine hroots.imp_of_mem ?_
  intro s t hs ht hne heq
  obtain ⟨h1, r1⟩ := tags23_span hs
  obtain ⟨h2, r2⟩ := tags23_span ht
  exact hne (tagIdeal_injective good23 r1 r2 (h1.symm.trans (heq.trans h2)))

/-- Every ideal of absolute norm 23 is generated by one of the five witnesses. -/
theorem tags23_cover (P : Ideal O) (hP : P.absNorm = 23) :
    ∃ t ∈ tags23, P = Ideal.span {t.2.element} := by
  obtain ⟨r, hr, rfl⟩ := exists_tag_of_absNorm good23 P hP
  have hmem : ∀ r : ZMod 23, (r = 4 ∨ r = 9 ∨ r = 10 ∨ r = 20 ∨ r = 21) →
      ∃ t ∈ tags23, (t.1 : ZMod 23) = r := by
    decide +kernel
  obtain ⟨t, ht, rfl⟩ := hmem r ((roots23 r).mp hr)
  exact ⟨t, ht, (tags23_span ht).1.symm⟩


/-- Linear residue certificate for the five roots of F modulo 23 (generated by `residue_certificate.generate`). -/
def cover23 : ElevenResidueCertificate.Certificate := ⟨[
  ⟨true, [], [0, 1]⟩,
  ⟨false, [], [0, 0, 1]⟩,
  ⟨true, [], [0, 0, 0, 0, 0, 1]⟩,
  ⟨true, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨true, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩
], [13, 9, 7, 15, 16, 20, 12, 22, 2, 20, 12, 9, 15, 6, 18, 10, 15, 18], [11, 7, 9, 1, 19, 22, 11, 5, 22, 12, 8, 10, 20, 16, 15, 17, 5, 13, 8, 5]⟩


set_option maxRecDepth 16000 in
theorem family23_checked : familyChecked 23 tags23 cover23 = true := by
  decide +kernel

/-- The same coverage, now from the linear certificate instead of enumerating ZMod 23. -/
theorem tags23_cover' (P : Ideal O) (hP : P.absNorm = 23) :
    ∃ t ∈ tags23, P = Ideal.span {t.2.element} :=
  familyChecked_cover good23 family23_checked P hP

end Proofs.Beal.ElevenResidueTags
