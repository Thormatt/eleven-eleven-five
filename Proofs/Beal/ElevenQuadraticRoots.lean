module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Basic

/-! # Evaluating a quadratic Mumford polynomial as a field norm -/

@[expose] public section

namespace Proofs.Beal.ElevenQuadraticRoots

open Polynomial Matrix

variable {L : Type*} [Field L] {Q v : L[X]}

/-- The norm of the distinguished root minus t in the quadratic algebra is Q(t).
This identity also holds for split and inseparable monic quadratics. -/
theorem norm_root_sub (hQ : Q.Monic) (hdeg : Q.natDegree = 2) (t : L) :
    Algebra.norm L (AdjoinRoot.root Q - algebraMap L (AdjoinRoot Q) t) = Q.eval t := by
  classical
  let b := AdjoinRoot.powerBasis hQ.ne_zero
  let M := Algebra.leftMulMatrix b.basis b.gen
  have hp : M.charpoly = Q :=
    (charpoly_leftMulMatrix b).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hQ)
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes]
  change (M - Matrix.scalar (Fin b.dim) t).det = Q.eval t
  rw [← neg_sub (Matrix.scalar (Fin b.dim) t) M, Matrix.det_neg, ← Matrix.eval_charpoly, hp]
  simp [b, hdeg]

/-- At the distinguished root, the second Mumford polynomial gives an ordinate on the quintic. -/
theorem root_point {θ : L} (hv : Q ∣ (X^5 - C (θ^5)) - v^2) :
    (AdjoinRoot.mk Q v)^2 = (AdjoinRoot.root Q)^5 - (algebraMap L (AdjoinRoot Q) θ)^5 := by
  have h := AdjoinRoot.mk_eq_zero.mpr hv
  have hc : AdjoinRoot.mk Q (C (θ^5)) = (algebraMap L (AdjoinRoot Q) θ)^5 :=
    map_pow (algebraMap L (AdjoinRoot Q)) θ 5
  rw [map_sub, map_sub, hc, map_pow, AdjoinRoot.mk_X, map_pow, sub_eq_zero] at h
  exact h.symm

end Proofs.Beal.ElevenQuadraticRoots
