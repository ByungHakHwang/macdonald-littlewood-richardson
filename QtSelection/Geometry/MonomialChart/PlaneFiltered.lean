import QtSelection.Geometry.MonomialChart.FerrersWeight
import QtSelection.Geometry.MonomialChart.StandardRemainder
import QtSelection.Geometry.MonomialChart.WeightedOrbit
import QtSelection.Geometry.MonomialTangent.TraceBridgeDiagram

/-!
# The order filtration on the standard plane chart
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open MvPolynomial Representable
open QuadraticChart (Plane PlaneVar)

variable {K : Type*} [Field K] (I : Ideal (Plane (R := K)))
set_option quotPrecheck false
set_option hygiene false
local notation "Cells" => {c : ℕ × ℕ // c ∈ YoungDiagram.cells (ferrersDiagram I)}
local notation "words" => fun c : Cells ↦ Prod.swap (Subtype.val c)
set_option hygiene true

variable [Module.Finite K (Plane (R := K) ⧸ I)]

private def standardChartIdeal : ChartIdeal K words :=
  ⟨I, ferrersBasis I, ferrersBasis_apply I⟩

/-- The matrix point of the plane quotient in its standard monomial basis. -/
def planeStandardPoint : MatrixPoint K words :=
  MatrixPoint.ofOperators ((standardChartIdeal I).toOperators (Pi.basisFun K Cells))

theorem planeStandardPoint_ideal : (planeStandardPoint I).toOperators.ideal = I := by
  have h := MatrixPoint.equivOperators.apply_symm_apply
    ((standardChartIdeal I).toOperators (Pi.basisFun K Cells))
  change (planeStandardPoint I).toOperators = _ at h
  rw [h, ChartIdeal.ideal_toOperators]
  rfl

private theorem standardChartIdeal_basis : (standardChartIdeal I).basis = ferrersBasis I := by
  ext i
  rw [ChartIdeal.basis_apply]
  exact (ferrersBasis_apply I i).symm

private theorem standardChartAction_entry (f : Plane (R := K)) (i j : Cells) :
    LinearMap.toMatrixAlgEquiv' ((standardChartIdeal I).action (Pi.basisFun K Cells) f) i j =
      (ferrersBasis I).repr (Ideal.Quotient.mk I (f * word (words j))) i := by
  let J := standardChartIdeal I
  let B := Pi.basisFun K Cells
  have hInv : (J.basisEquiv B).symm (B j) = J.basis j := by
    rw [← J.basisEquiv_apply B j, LinearEquiv.symm_apply_apply]
  have hEquiv : J.basisEquiv B = J.basis.equivFun := by
    apply J.basis.ext'
    intro k
    rw [J.basisEquiv_apply B]
    funext i
    simp only [B, Pi.basisFun_apply, Module.Basis.equivFun_self]
    by_cases h : k = i
    · subst k
      simp
    · simp [h, Ne.symm h]
  rw [LinearMap.toMatrixAlgEquiv'_apply, ← Pi.basisFun_apply]
  change J.action B f (B j) i = _
  rw [J.action_apply B, hInv, hEquiv, ChartIdeal.basis_apply, ← map_mul]
  change (standardChartIdeal I).basis.equivFun (Ideal.Quotient.mk I (f * word (words j))) i = _
  rw [standardChartIdeal_basis]
  rfl

private def standardCell (c : Cells) : Standard planeOrder I :=
  ⟨exponentCoordinates.symm c.val, (mem_ferrersDiagram_iff I c.val).mp c.property⟩

private theorem ferrersBasis_repr_monomial_eq_zero {a : PlaneVar →₀ ℕ} (i : Cells)
    (h : planeOrder.toSyn a < planeOrder.toSyn (standardCell I i).val) :
    (ferrersBasis I).repr (Ideal.Quotient.mk I (monomial a 1)) i = 0 := by
  unfold ferrersBasis
  rw [Module.Basis.repr_reindex_apply]
  exact standardBasis_repr_monomial_eq_zero_of_lt planeOrder I a (standardCell I i) h

private theorem standardChartAction_order (v : PlaneVar) (i j : Cells)
    (h : LinearMap.toMatrixAlgEquiv' ((standardChartIdeal I).action (Pi.basisFun K Cells) (X v)) i j ≠ 0) :
    planeOrder.toSyn (standardCell I i).val ≤
      planeOrder.toSyn (Finsupp.single v 1 + (standardCell I j).val) := by
  by_contra hlt
  apply h
  rw [standardChartAction_entry]
  change (ferrersBasis I).repr (Ideal.Quotient.mk I (X v * word j.val.swap)) i = 0
  rw [word_swap_eq_monomial, X, monomial_mul_monomial, one_mul]
  exact ferrersBasis_repr_monomial_eq_zero I i (lt_of_not_ge hlt)

private theorem standardCell_x (i : Cells) : (standardCell I i).val .x = (words i).1 := by
  simp [standardCell, exponentCoordinates, Finsupp.add_apply]

private theorem standardCell_y (i : Cells) : (standardCell I i).val .y = (words i).2 := by
  simp [standardCell, exponentCoordinates, Finsupp.add_apply]

private theorem standardCell_weight (dx : ℕ) (i : Cells) :
    planeWeight dx (standardCell I i).val = MatrixPoint.wordWeight dx 1 (words i) := by
  simp [planeWeight, MatrixPoint.wordWeight, standardCell_x, standardCell_y, Nat.mul_comm]

private def axisWeight (dx : ℕ) : PlaneVar → ℕ
  | .x => dx
  | .y => 1

private theorem shiftedStandardCell_weight (dx : ℕ) (v : PlaneVar) (j : Cells) :
    planeWeight dx (Finsupp.single v 1 + (standardCell I j).val) =
      MatrixPoint.wordWeight dx 1 (words j) + axisWeight dx v := by
  classical
  cases v <;>
    simp [planeWeight, MatrixPoint.wordWeight, standardCell_x, standardCell_y, axisWeight,
      Finsupp.add_apply, mul_add, Nat.mul_comm, add_left_comm, add_comm, add_assoc]

private theorem standardChartAction_weight (N : ℕ) (hN : ∀ i : Cells, (words i).2 ≤ N)
    (v : PlaneVar) (i j : Cells)
    (h : LinearMap.toMatrixAlgEquiv' ((standardChartIdeal I).action (Pi.basisFun K Cells) (X v)) i j ≠ 0) :
    MatrixPoint.wordWeight (N + 1) 1 (words i) ≤
      MatrixPoint.wordWeight (N + 1) 1 (words j) + axisWeight (N + 1) v := by
  classical
  let a := (standardCell I i).val
  let b := Finsupp.single v 1 + (standardCell I j).val
  have hab : planeWeight (N + 1) a ≤ planeWeight (N + 1) b := by
    rcases lt_or_eq_of_le (standardChartAction_order I v i j h) with hlt | heq
    · apply (planeWeight_lt_of_planeOrder_lt _ hlt).le
      rw [standardCell_y]
      exact hN i
    · have hs : a = b := planeOrder.toSyn.injective heq
      rw [hs]
  simpa only [a, b, standardCell_weight, shiftedStandardCell_weight] using hab

/-- Any upper bound on the vertical exponents gives a positive weight filtration. -/
theorem planeStandardPoint_weightSupported (N : ℕ) (hN : ∀ i : Cells, (words i).2 ≤ N) :
    matrixWeightSupported (MatrixPoint.wordWeight (N + 1) 1 ∘ words) (N + 1) (planeStandardPoint I).x ∧
      matrixWeightSupported (MatrixPoint.wordWeight (N + 1) 1 ∘ words) 1 (planeStandardPoint I).y := by
  constructor
  · intro i j h
    exact standardChartAction_weight I N hN .x i j h
  · intro i j h
    exact standardChartAction_weight I N hN .y i j h

private def shiftCell (v : PlaneVar) (c : ℕ × ℕ) : ℕ × ℕ :=
  match v with
  | .x => (c.1, c.2 + 1)
  | .y => (c.1 + 1, c.2)

private theorem shiftedStandardCell_coords (v : PlaneVar) (j : Cells) :
    exponentCoordinates (Finsupp.single v 1 + (standardCell I j).val) = shiftCell v j.val := by
  classical
  cases v <;> apply Prod.ext <;>
    simp [exponentCoordinates, Finsupp.add_apply, standardCell_x, standardCell_y, shiftCell,
      Nat.add_comm]

private theorem standardChartAction_weighted_eval_zero (N : ℕ) (hN : ∀ i : Cells, (words i).2 ≤ N)
    (v : PlaneVar) (i j : Cells) :
    ((weightedMatrix (MatrixPoint.wordWeight (N + 1) 1 ∘ words)
      (axisWeight (N + 1) v)
      (LinearMap.toMatrixAlgEquiv' ((standardChartIdeal I).action (Pi.basisFun K Cells) (X v)))).map
        (Polynomial.evalRingHom 0)) i j = if shiftCell v j.val = i.val then 1 else 0 := by
  classical
  let A := LinearMap.toMatrixAlgEquiv' ((standardChartIdeal I).action (Pi.basisFun K Cells) (X v))
  let a := (standardCell I i).val
  let b := Finsupp.single v 1 + (standardCell I j).val
  let d := axisWeight (N + 1) v
  let w := MatrixPoint.wordWeight (N + 1) 1 ∘ words
  have ha : matrixWeightSupported w d A := standardChartAction_weight I N hN v
  have haCoords : exponentCoordinates a = i.val := exponentCoordinates.apply_symm_apply _
  have hbCoords : exponentCoordinates b = shiftCell v j.val := shiftedStandardCell_coords I v j
  have hwa : planeWeight (N + 1) a = w i := standardCell_weight I (N + 1) i
  have hwb : planeWeight (N + 1) b = w j + d := shiftedStandardCell_weight I (N + 1) v j
  change ((weightedMatrix w d A).map (Polynomial.evalRingHom 0)) i j = _
  rw [weightedMatrix_eval_zero w ha]
  by_cases hCoord : shiftCell v j.val = i.val
  · have hExp : b = a := exponentCoordinates.injective (hbCoords.trans (hCoord.trans haCoords.symm))
    have hWeight : w i = w j + d := hwa.symm.trans ((congrArg (planeWeight (N + 1)) hExp.symm).trans hwb)
    have hEntry : A i j = 1 := by
      dsimp only [A]
      rw [standardChartAction_entry]
      change (ferrersBasis I).repr (Ideal.Quotient.mk I (X v * word j.val.swap)) i = 1
      rw [word_swap_eq_monomial, X, monomial_mul_monomial, one_mul]
      change (ferrersBasis I).repr (Ideal.Quotient.mk I (monomial b 1)) i = 1
      rw [hExp]
      change (ferrersBasis I).repr (Ideal.Quotient.mk I (monomial (exponentCoordinates.symm i.val) 1)) i = 1
      rw [← word_swap_eq_monomial, ← ferrersBasis_apply]
      simp
    simp only [hCoord, hWeight, hEntry, ite_true]
  · by_cases hWeight : w i = w j + d
    · have hEntry : A i j = 0 := by
        by_contra hNZ
        have hlt : planeOrder.toSyn a < planeOrder.toSyn b := by
          refine lt_of_le_of_ne (standardChartAction_order I v i j hNZ) fun he ↦ hCoord ?_
          exact hbCoords.symm.trans ((congrArg exponentCoordinates (planeOrder.toSyn.injective he).symm).trans haCoords)
        have hle : a .y ≤ N := (standardCell_y I i).trans_le (hN i)
        have hStrict := planeWeight_lt_of_planeOrder_lt hle hlt
        rw [hwa, hwb, hWeight] at hStrict
        exact (lt_irrefl _ hStrict)
      simp [hCoord, hWeight, hEntry]
    · simp [hCoord, hWeight]

/-- A shared admissible bound on the vertical exponents gives a weighted
deformation to the standard monomial quotient. -/
theorem exists_planeStandardPoint_weightedDeformation_of_bound
    (hpos : 0 < Module.finrank K (Plane (R := K) ⧸ I))
    (N : ℕ) (hN : ∀ i : Cells, (words i).2 ≤ N) :
    ∃ P : MatrixPoint (Polynomial K) words,
      P.map (Polynomial.evalRingHom 1) = planeStandardPoint I ∧
      P.map (Polynomial.evalRingHom 0) = TraceBridge.diagramMatrixPoint K (ferrersDiagram I) ∧
      ∀ u : Kˣ, P.map (Polynomial.evalRingHom (u : K)) =
        (planeStandardPoint I).rescaleChart (u ^ (N + 1)) u := by
  obtain ⟨hx, hy⟩ := planeStandardPoint_weightSupported I N hN
  let origin : Cells := ⟨(0, 0), origin_mem_ferrersDiagram I hpos⟩
  let P := MatrixPoint.weightedPolynomialPoint (planeStandardPoint I) (N + 1) 1 origin rfl hx hy
  refine ⟨P, MatrixPoint.weightedPolynomialPoint_eval_one _ _ _ _ _ _ _, ?_, ?_⟩
  · apply MatrixPoint.ext_data
    · apply Matrix.ext
      intro i j
      rw [TraceBridge.diagramMatrixPoint_x_apply]
      exact standardChartAction_weighted_eval_zero I N hN .x i j
    · apply Matrix.ext
      intro i j
      rw [TraceBridge.diagramMatrixPoint_y_apply]
      exact standardChartAction_weighted_eval_zero I N hN .y i j
    · funext i
      rw [TraceBridge.diagramMatrixPoint_vector_apply]
      change Polynomial.evalRingHom (0 : K) ((Pi.single origin 1 : Cells → Polynomial K) i) = _
      by_cases hi : i = origin
      · subst i
        simp [origin]
      · have hn : (0, 0) ≠ i.val := fun he ↦ hi (Subtype.ext he.symm)
        simp [hi, hn]
  · intro u
    simpa only [pow_one] using weightedPolynomialPoint_eval_unit
      (planeStandardPoint I) (N + 1) 1 u origin rfl hx hy

end QtSelection.Geometry.MonomialChart
