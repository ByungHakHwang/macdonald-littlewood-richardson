import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Trace

/-!
# Alternating traces of exterior powers

In the exterior basis, a diagonal entry of the induced endomorphism is
the corresponding principal minor. The characteristic polynomial then
gives the alternating trace identity used for a Koszul character.
-/

noncomputable section

namespace QtSelection.Geometry.Character

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder ι] [Fintype ι]

private theorem exteriorDiagonal (b : Module.Basis ι R M) (f : M →ₗ[R] M)
    (r : ℕ) (s : Set.powersetCard ι r) :
    (b.exteriorPower r).repr (exteriorPower.map r f (b.exteriorPower r s)) s =
      ((LinearMap.toMatrix b b f).submatrix (Subtype.val : s.val → ι)
        (Subtype.val : s.val → ι)).det := by
  rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  let e : Fin r ≃ s.val := (Set.powersetCard.orderIsoOfFin s).toEquiv
  let A : Matrix s.val s.val R :=
    (LinearMap.toMatrix b b f).submatrix (Subtype.val : s.val → ι) (Subtype.val : s.val → ι)
  change _ = A.det
  calc
    _ = (Matrix.transpose (A.submatrix e e)).det := by
      congr 1
      ext i j
      simp only [Matrix.of_apply, Function.comp_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        A, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
      rfl
    _ = A.det := (Matrix.det_transpose _).trans (Matrix.det_submatrix_equiv_self e A)

/-- The trace on the exterior power is the sum of the corresponding principal minors. -/
theorem exteriorTrace_eq_sum_principalMinors (b : Module.Basis ι R M) (f : M →ₗ[R] M)
    (r : ℕ) :
    LinearMap.trace R (⋀[R]^r M) (exteriorPower.map r f) =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard r,
        ((LinearMap.toMatrix b b f).submatrix (Subtype.val : s → ι)
          (Subtype.val : s → ι)).det := by
  classical
  let minor (s : Finset ι) :=
    ((LinearMap.toMatrix b b f).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det
  calc
    _ = ∑ s : Set.powersetCard ι r, minor s.val := by
      rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower r), Matrix.trace]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      exact exteriorDiagonal b f r s
    _ = ∑ s ∈ (Finset.univ : Finset ι).powersetCard r, minor s := by
      let L := (Finset.univ : Finset ι).powersetCard r
      let e : Set.powersetCard ι r ≃ L :=
        Equiv.subtypeEquivRight (fun s => by simp [L, Set.powersetCard])
      have hs := Fintype.sum_equiv e (fun s => minor s.val) (fun s => minor s.val)
        (fun s => rfl)
      calc
        _ = ∑ s : L, minor s.val := hs
        _ = _ := by simpa [Finset.univ_eq_attach] using Finset.sum_attach L minor

/-- The signed exterior-power trace is the coefficient of the reversed characteristic
polynomial. -/
theorem charpolyRev_coeff_eq_exteriorTrace [Nontrivial R]
    (b : Module.Basis ι R M) (f : M →ₗ[R] M) (r : ℕ) (hr : r ≤ Fintype.card ι) :
    (LinearMap.toMatrix b b f).charpolyRev.coeff r =
      (-1 : R) ^ r * LinearMap.trace R (⋀[R]^r M) (exteriorPower.map r f) := by
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    Polynomial.revAt_le hr, Matrix.charpoly_coeff_eq_sum_minors _ r hr,
    exteriorTrace_eq_sum_principalMinors b f r]

/-- The alternating sum of all exterior-power traces is `det (1 - f)`. -/
theorem alternating_exteriorTrace_eq_det (b : Module.Basis ι R M) (f : M →ₗ[R] M) :
    (∑ r ∈ Finset.range (Fintype.card ι + 1),
      (-1 : R) ^ r * LinearMap.trace R (⋀[R]^r M) (exteriorPower.map r f)) =
      (1 - LinearMap.toMatrix b b f).det := by
  nontriviality R
  let A := LinearMap.toMatrix b b f
  have hdeg : A.charpolyRev.natDegree < Fintype.card ι + 1 := by
    rw [← Matrix.reverse_charpoly]
    exact (Polynomial.reverse_natDegree_le _).trans_lt (by simp)
  have hsum := Polynomial.eval_eq_sum_range' hdeg (1 : R)
  simp only [one_pow, mul_one] at hsum
  calc
    _ = ∑ r ∈ Finset.range (Fintype.card ι + 1), A.charpolyRev.coeff r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      exact (charpolyRev_coeff_eq_exteriorTrace b f r
        (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).symm
    _ = A.charpolyRev.eval 1 := hsum.symm
    _ = _ := by
      rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [h, A]

end QtSelection.Geometry.Character
