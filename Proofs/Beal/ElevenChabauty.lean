module

public import Proofs.Beal.ElevenCurve
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Dyadic descent on the rational-coordinate disk

A global point whose local halving classes avoid the two nonzero disk classes
can be divided by every power of two. This excludes points of finite local
2-divisibility depth, including those supplied by the disk logarithm at a
nonzero parameter. Odd-order torsion can be divided indefinitely, so the
finite-depth hypothesis is essential.
-/

@[expose] public section

namespace Proofs.Beal

/-- Maps in the 2-descent square. Here `G` is the global Jacobian group, `L`
the local group, `S` the global Selmer group and `V` the local squareclass group. -/
structure TwoDescentMaps (G L S V : Type*) [AddCommGroup G] [AddCommGroup L]
    [AddCommGroup S] [AddCommGroup V] where
  localize : G →+ L
  globalClass : G →+ S
  localClass : L →+ V
  restrict : S →+ V
  commute (P : G) : restrict (globalClass P) = localClass (localize P)
  restrict_injective : Function.Injective restrict
  half_of_kernel (P : G) : globalClass P = 0 → ∃ Q : G, (2 : ℕ) • Q = P

namespace TwoDescentMaps

variable {G L S V : Type*} [AddCommGroup G] [AddCommGroup L]
  [AddCommGroup S] [AddCommGroup V]

/-- On a disk with local halving classes in `{0,A,B}`, exclusion of `A,B` from the
restricted Selmer group forces every global point on the disk to be infinitely
2-divisible. The conclusion holds even when the group has torsion. -/
theorem exists_dyadic_preimage (M : TwoDescentMaps G L S V) (D : G) {A B : V}
    (hA : A ∉ Set.range M.restrict) (hB : B ∉ Set.range M.restrict)
    (halves : ∀ (n : ℕ) (P : L), (2 ^ n : ℕ) • P = M.localize D →
      M.localClass P = 0 ∨ M.localClass P = A ∨ M.localClass P = B) :
    ∀ n : ℕ, ∃ Q : G, (2 ^ n : ℕ) • Q = D := by
  intro n
  induction n with
  | zero => exact ⟨D, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    have hloc : (2 ^ n : ℕ) • M.localize Q = M.localize D := by
      rw [← map_nsmul, hQ]
    have hzero : M.localClass (M.localize Q) = 0 := by
      rcases halves n _ hloc with h | h | h
      · exact h
      · exact False.elim (hA ⟨M.globalClass Q, (M.commute Q).trans h⟩)
      · exact False.elim (hB ⟨M.globalClass Q, (M.commute Q).trans h⟩)
    have hglobal : M.globalClass Q = 0 := M.restrict_injective (by
      rw [M.commute, hzero, map_zero])
    obtain ⟨R, hR⟩ := M.half_of_kernel Q hglobal
    exact ⟨R, by rw [pow_succ, mul_smul, hR, hQ]⟩

/-- A global point with the stated local class list cannot have finite local
halving depth. The bound may vary from point to point. -/
theorem contradicts_finite_depth (M : TwoDescentMaps G L S V) (D : G) {A B : V}
    (hA : A ∉ Set.range M.restrict) (hB : B ∉ Set.range M.restrict)
    (halves : ∀ (n : ℕ) (P : L), (2 ^ n : ℕ) • P = M.localize D →
      M.localClass P = 0 ∨ M.localClass P = A ∨ M.localClass P = B)
    (depth : ∃ n : ℕ, ∀ P : L, (2 ^ n : ℕ) • P ≠ M.localize D) : False := by
  obtain ⟨n, hn⟩ := depth
  obtain ⟨Q, hQ⟩ := M.exists_dyadic_preimage D hA hB halves n
  exact hn (M.localize Q) (by rw [← map_nsmul, hQ])

end TwoDescentMaps

/-- A nonzero coordinate of the integral local logarithm bounds dyadic depth.
The first impossible division is by `2^(v₂(log D)+1)` for this coordinate. -/
theorem finite_dyadic_depth_of_log {L : Type*} [AddCommGroup L]
    (logCoordinate : L →+ ℤ_[2]) (D : L) (hne : logCoordinate D ≠ 0) :
    ∀ P : L, (2 ^ ((logCoordinate D).valuation + 1) : ℕ) • P ≠ D := by
  intro P hP
  let n := (logCoordinate D).valuation + 1
  have h : (2 : ℤ_[2]) ^ n * logCoordinate P = logCoordinate D := by
    simpa [n, nsmul_eq_mul] using congrArg logCoordinate hP
  have hp : logCoordinate P ≠ 0 := by
    intro hz
    exact hne (by simpa [hz] using h.symm)
  have hv := congrArg PadicInt.valuation h
  rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by rfl, PadicInt.valuation_p_pow_mul _ _ hp] at hv
  dsimp [n] at hv
  omega

/-- The logarithm only needs to be defined on the reduction kernel `U`.
An exponent `N` of the reduction group sends every possible local half into `U`.
For the C3 Jacobian the order of the reduction group gives `N = 1025`. -/
theorem finite_dyadic_depth_of_kernel_log {L : Type*} [AddCommGroup L] (U : AddSubgroup L)
    (N : ℕ) (hN : N ≠ 0) (hU : ∀ P : L, N • P ∈ U) (logCoordinate : U →+ ℤ_[2])
    (D : U) (hne : logCoordinate D ≠ 0) :
    ∃ n : ℕ, ∀ P : L, (2 ^ n : ℕ) • P ≠ (D : L) := by
  have hND : logCoordinate (N • D) ≠ 0 := by
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hN) hne
  refine ⟨(logCoordinate (N • D)).valuation + 1, ?_⟩
  intro P hP
  apply finite_dyadic_depth_of_log logCoordinate (N • D) hND ⟨N • P, hU P⟩
  apply Subtype.ext
  change (2 ^ _ : ℕ) • (N • P) = N • (D : L)
  rw [smul_comm, hP]

/-- Sufficient global and local arithmetic inputs for excluding the original
integer bases. For each nonzero disk parameter the same global divisor must
satisfy the local class list and the finite-depth bound. -/
theorem eleven_zero_of_chabauty
    {K G L S V : Type*} [Field K] [CharZero K] [AddCommGroup G] [AddCommGroup L]
    [AddCommGroup S] [AddCommGroup V] (M : TwoDescentMaps G L S V)
    {A B : V} (hA : A ∉ Set.range M.restrict) (hB : B ∉ Set.range M.restrict)
    {a b u : ℤ} {t w : K} (hs : ¬ (2 : ℤ) ∣ a + b) (h₂ : (2 : ℤ) ∣ a * b)
    (hu : a + b = u ^ 5) (hw : (a : K) ^ 2 + t * a * b + (b : K) ^ 2 = w ^ 5)
    (disk : ∀ (x : K) (z : ℚ), ¬ 2 ∣ z.den →
      (2 - t) * (2 * (z : K)) * (2 * (z : K) + 1) = x ^ 5 - 1 → z ≠ 0 →
      ∃ D : G,
        (∀ (n : ℕ) (P : L), (2 ^ n : ℕ) • P = M.localize D →
          M.localClass P = 0 ∨ M.localClass P = A ∨ M.localClass P = B) ∧
        ∃ n : ℕ, ∀ P : L, (2 ^ n : ℕ) • P ≠ M.localize D) : a * b = 0 := by
  apply eleven_zero_of_disk_points hs h₂ hu hw
  intro x z hz heq
  by_contra hn
  obtain ⟨D, halves, depth⟩ := disk x z hz heq hn
  exact M.contradicts_finite_depth D hA hB halves depth

end Proofs.Beal
