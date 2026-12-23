import QtSelection.Geometry.Character.CycleSign
import QtSelection.Geometry.Character.CyclicDeterminant
import QtSelection.Geometry.Character.ExteriorTrace
import QtSelection.Geometry.Character.KernelNormalization

/-!
# The sign-twisted exterior trace on two permutation copies

The two blocks carry the two coordinate weights. The alternating trace
on their exterior powers is the product of the cycle determinants.
-/

noncomputable section

namespace QtSelection.Geometry.Character

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- The coordinate endomorphism on two copies of a finite permutation space. -/
def permutationCoordinateMap (p : Equiv.Perm α) (u v : R) :
    (α ⊕ α → R) →ₗ[R] (α ⊕ α → R) :=
  Matrix.toLin (Pi.basisFun R (α ⊕ α)) (Pi.basisFun R (α ⊕ α))
    (Matrix.fromBlocks (u • p.permMatrix R) 0 0 (v • p.permMatrix R))

private theorem alternating_exteriorTrace_toLin {ι : Type*} [Fintype ι] [LinearOrder ι]
    (d : DecidableEq ι) (b : Module.Basis ι R (ι → R)) (A : Matrix ι ι R) :
    let _ : DecidableEq ι := d
    (∑ r ∈ Finset.range (Fintype.card ι + 1),
      (-1 : R) ^ r * LinearMap.trace R (⋀[R]^r (ι → R))
        (exteriorPower.map r (Matrix.toLin b b A))) = (1 - A).det := by
  have hd : d = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst d
  dsimp only
  rw [alternating_exteriorTrace_eq_det b, LinearMap.toMatrix_toLin]

/-- The alternating exterior trace is the unsigned Koszul contribution of the cycles. -/
theorem alternating_exteriorTrace_permutation (p : Equiv.Perm α) (u v : R) :
    (∑ r ∈ Finset.range (Fintype.card (α ⊕ α) + 1),
      (-1 : R) ^ r * LinearMap.trace R (⋀[R]^r (α ⊕ α → R))
        (exteriorPower.map r (permutationCoordinateMap p u v))) =
      (p.partition.parts.map fun r => (1 - u ^ r) * (1 - v ^ r)).prod := by
  let d : DecidableEq (α ⊕ α) := inferInstance
  let b := Pi.basisFun R (α ⊕ α)
  let A := Matrix.fromBlocks (u • p.permMatrix R) 0 0 (v • p.permMatrix R)
  have hblock : 1 - A = Matrix.fromBlocks (1 - u • p.permMatrix R) 0 0
      (1 - v • p.permMatrix R) := by
    rw [← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp [sub_eq_add_neg]
  calc
    _ = (1 - A).det := by
      let e := Fintype.equivFin (α ⊕ α)
      let : LinearOrder (α ⊕ α) := LinearOrder.lift' e e.injective
      exact alternating_exteriorTrace_toLin d b A
    _ = _ := by
      rw [hblock, Matrix.det_fromBlocks_zero₂₁, det_one_sub_smul_permMatrix_partition,
        det_one_sub_smul_permMatrix_partition, Multiset.prod_map_mul]

/-- The sign times the alternating exterior trace is the sign-Koszul cycle product. -/
theorem sign_mul_alternating_exteriorTrace_permutation {K : Type*} [Field K]
    (p : Equiv.Perm α) (q t : K) :
    (↑(permutationSign (k := K) (MonoidHom.id (Equiv.Perm α)) p) : K) *
      (∑ r ∈ Finset.range (Fintype.card (α ⊕ α) + 1),
        (-1 : K) ^ r * LinearMap.trace K (⋀[K]^r (α ⊕ α → K))
          (exteriorPower.map r (permutationCoordinateMap p q t⁻¹))) =
      (p.partition.parts.map (koszulCycleWeight q t)).prod := by
  rw [alternating_exteriorTrace_permutation, permutationSign_eq_prod_parts]
  simp only [MonoidHom.id_apply]
  simp_rw [show ∀ r, koszulCycleWeight q t r =
    (-1 : K) ^ (r - 1) * ((1 - q ^ r) * (1 - (t⁻¹) ^ r)) by
      intro r
      exact mul_assoc _ _ _]
  exact (Multiset.prod_map_mul (f := fun r => (-1 : K) ^ (r - 1))
    (g := fun r => (1 - q ^ r) * (1 - (t⁻¹) ^ r))).symm

end QtSelection.Geometry.Character
