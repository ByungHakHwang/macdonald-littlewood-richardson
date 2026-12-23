import QtSelection.Geometry.Character.MonomialTripleCoordinateTrace

/-!
# Polynomial weights in the monomial triple coordinate ordering
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Koszul


variable (K : Type) [CommRing K] {n m : ℕ}

/-- The weight of a polynomial variable depends on its plane axis. -/
def monomialTriplePolynomialAxisWeight (s t : Kˣ) (i : Fin (2 * (n + m))) : Kˣ :=
  CycleForm.pencilWeights s t (((orderedLabelCoordinateEquivFin.{0} (n + m)).symm i).2)

/-- The block permutation preserves the plane axis and its weight. -/
theorem monomialTriplePolynomialAxisWeight_perm (s t : Kˣ)
    (g : OrderedMatchingPerm.{0} n m) (i : Fin (2 * (n + m))) :
    monomialTriplePolynomialAxisWeight K s t (orderedTripleEquationPerm g i) =
      monomialTriplePolynomialAxisWeight K s t i := by
  unfold monomialTriplePolynomialAxisWeight
  simp [orderedTripleEquationPerm, Equiv.permCongr_apply]

/-- The polynomial-variable matrix agrees with the matrix of the native
coordinate action on the monomial triple complex. -/
theorem monomialTriplePolynomialWeightedMatrix_eq (s t : Kˣ) (g : OrderedMatchingPerm.{0} n m) :
    equationWeightedPermutationMatrix (orderedTripleChartKoszulPerm g)
        (fun i ↦ (monomialTriplePolynomialAxisWeight K s t i.down : K)) =
      monomialTripleFibreScaleMatrix K s t * ((orderedTripleChartKoszulPerm g)⁻¹).permMatrix K := by
  let ρ := orderedTripleChartKoszulPerm g
  let w (i : KoszulFin.{0} (2 * (n + m))) := (monomialTriplePolynomialAxisWeight K s t i.down : K)
  have hw (i : KoszulFin.{0} (2 * (n + m))) : w (ρ i) = w i :=
    congrArg (fun x : Kˣ ↦ (x : K)) (monomialTriplePolynomialAxisWeight_perm K s t g i.down)
  have hDiag : monomialTripleFibreScaleMatrix K (n := n) (m := m) s t = Matrix.diagonal w := by
    unfold monomialTripleFibreScaleMatrix
    congr 1
    funext i
    change CycleForm.pencilWeights (s : K) (t : K)
        (((orderedLabelCoordinateEquivFin.{0} (n + m)).symm i.down).2) =
      (monomialTriplePolynomialAxisWeight K s t i.down : K)
    unfold monomialTriplePolynomialAxisWeight CycleForm.pencilWeights
    split <;> rfl
  change equationWeightedPermutationMatrix ρ w = _ * (ρ⁻¹).permMatrix K
  rw [hDiag]
  ext i j
  rw [Matrix.diagonal_mul]
  have hPerm : (ρ⁻¹).permMatrix K i j = if i = ρ j then 1 else 0 := by
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rw [hPerm]
  by_cases h : i = ρ j
  · subst i
    simp [equationWeightedPermutationMatrix, hw]
  · simp [equationWeightedPermutationMatrix, h]

end QtSelection.Geometry.Character
