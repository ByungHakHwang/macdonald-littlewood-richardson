import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The perfect product pairing of a monic extension
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

variable {R : Type*} [CommRing R] {p : R[X]}

/-- Extract the highest coefficient of the remainder modulo a positive-degree
monic polynomial. -/
def adjoinRootTopCoefficient (hp : p.Monic) (hd : 0 < p.natDegree) :
    AdjoinRoot p →ₗ[R] R :=
  (AdjoinRoot.powerBasis' hp).basis.coord ⟨p.natDegree - 1, by
    change p.natDegree - 1 < p.natDegree
    omega⟩

theorem adjoinRootTopCoefficient_pow (hp : p.Monic) (hd : 0 < p.natDegree)
    {k : ℕ} (hk : k < p.natDegree) :
    adjoinRootTopCoefficient hp hd (AdjoinRoot.root p ^ k) =
      if k = p.natDegree - 1 then 1 else 0 := by
  let b : Module.Basis (Fin p.natDegree) R (AdjoinRoot p) := (AdjoinRoot.powerBasis' hp).basis
  let i : Fin p.natDegree := ⟨k, hk⟩
  let t : Fin p.natDegree := ⟨p.natDegree - 1, by omega⟩
  have hi : b i = AdjoinRoot.root p ^ k := (AdjoinRoot.powerBasis' hp).basis_eq_pow i
  rw [← hi]
  change b.repr (b i) t = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff, i, t]

theorem adjoinRootTopCoefficient_eq_reindex_coord (hp : p.Monic) (hd : 0 < p.natDegree)
    {n : ℕ} (hdeg : p.natDegree = n + 1) :
    adjoinRootTopCoefficient hp hd =
      ((AdjoinRoot.powerBasis' hp).basis.reindex (finCongr hdeg)).coord (Fin.last n) := by
  apply LinearMap.ext
  intro x
  let b : Module.Basis (Fin p.natDegree) R (AdjoinRoot p) := (AdjoinRoot.powerBasis' hp).basis
  let t : Fin p.natDegree := ⟨p.natDegree - 1, by omega⟩
  change b.repr x t = (b.reindex (finCongr hdeg)).repr x (Fin.last n)
  rw [Module.Basis.repr_reindex_apply]
  congr 1
  apply Fin.ext
  simp only [t, finCongr_symm_apply_coe, Fin.val_last]
  omega

/-- Reversing the order of the second power basis makes the top-coefficient
product pairing upper triangular with diagonal entries one. -/
theorem adjoinRootTopCoefficient_pairing_bijective (hp : p.Monic) (hd : 0 < p.natDegree) :
    Function.Bijective ((LinearMap.mul R (AdjoinRoot p)).compr₂ₛₗ
      (adjoinRootTopCoefficient hp hd)) := by
  classical
  let b : Module.Basis (Fin p.natDegree) R (AdjoinRoot p) := (AdjoinRoot.powerBasis' hp).basis
  have hb (i : Fin p.natDegree) : b i = AdjoinRoot.root p ^ i.val :=
    (AdjoinRoot.powerBasis' hp).basis_eq_pow i
  let c := (b.reindex (Fin.revPerm : Equiv.Perm (Fin p.natDegree))).dualBasis
  let P := (LinearMap.mul R (AdjoinRoot p)).compr₂ₛₗ (adjoinRootTopCoefficient hp hd)
  let M := LinearMap.toMatrix b c P
  have hentry (i j : Fin p.natDegree) :
      M i j = adjoinRootTopCoefficient hp hd (AdjoinRoot.root p ^ (j.val + i.rev.val)) := by
    change (LinearMap.toMatrix b c P) i j = _
    rw [LinearMap.toMatrix_apply]
    change (b.reindex (Fin.revPerm : Equiv.Perm (Fin p.natDegree))).dualBasis.repr (P (b j)) i = _
    rw [Module.Basis.dualBasis_repr, Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    change adjoinRootTopCoefficient hp hd (b j * b i.rev) = _
    rw [hb j, hb i.rev, pow_add]
  have hdiag (i : Fin p.natDegree) : M i i = 1 := by
    rw [hentry]
    have hi : i.val + i.rev.val = p.natDegree - 1 := by
      have := i.isLt
      rw [Fin.val_rev]
      omega
    rw [hi, adjoinRootTopCoefficient_pow hp hd (by omega), ite_eq_left rfl]
  have htri : M.IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    have hlt : j.val + i.rev.val < p.natDegree - 1 := by
      have := i.isLt
      rw [Fin.val_rev]
      omega
    rw [hentry, adjoinRootTopCoefficient_pow hp hd (by omega), ite_eq_right hlt.ne]
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hdiag]
  let e := Matrix.toLinOfInv b c (Matrix.mul_nonsing_inv M hdet) (Matrix.nonsing_inv_mul M hdet)
  have hEq : (⇑e : AdjoinRoot p → _) = ⇑P := by
    funext x
    change Matrix.toLin b c (LinearMap.toMatrix b c P) x = P x
    rw [Matrix.toLin_toMatrix]
  rw [← hEq]
  exact e.bijective

end QtSelection.Geometry.Column
