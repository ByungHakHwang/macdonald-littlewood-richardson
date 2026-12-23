import QtSelection.Geometry.Column.AxisSwap
import QtSelection.Geometry.Column.ColumnMonomialPoint
import QtSelection.Geometry.MonomialTangent.Transpose

/-!
# The axis exchange at the actual monomial chart points

Transporting the monomial basis and exchanging the two multiplication
operators exchanges the plane variables in the corresponding ideal.
In particular this identifies the specialization at a diagram with the
specialization at its transpose.
-/

noncomputable section

open MvPolynomial
open scoped Matrix

namespace QtSelection.Geometry.MonomialChart.Representable

open QuadraticChart (Plane PlaneVar swapXY)

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CommRing R] {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ}

private theorem reindex_mulVec_comp (e : ι ≃ κ) (M : Matrix ι ι R) (x : ι → R) :
    (Matrix.reindexAlgEquiv R R e M) *ᵥ (x ∘ e.symm) = (M *ᵥ x) ∘ e.symm := by
  change (M.submatrix e.symm e.symm) *ᵥ (x ∘ e.symm) = _
  rw [Matrix.submatrix_mulVec_equiv]
  have h : (x ∘ e.symm) ∘ e = x := by funext i; simp
  rw [Equiv.symm_symm, h]

private theorem MatrixPoint.orbit_exchangeAxes (P : MatrixPoint R w) (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) (p : Plane (R := R)) :
    (P.exchangeAxes e h).toOperators.orbit p = P.toOperators.orbit (swapXY R p) ∘ e.symm := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hz : swapXY R (C r) = C r := by simp [swapXY]
    rw [hz, MvPolynomial.C_eq_smul_one, map_smul, map_smul, Operators.orbit_one, Operators.orbit_one]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
    rfl
  | mul_X p i hp =>
    rw [mul_comm p (X i), map_mul (swapXY R), Operators.orbit_X_mul, hp]
    cases i
    · rw [QuadraticChart.swapXY_X_x, Operators.orbit_X_mul]
      exact reindex_mulVec_comp e P.y _
    · rw [QuadraticChart.swapXY_X_y, Operators.orbit_X_mul]
      exact reindex_mulVec_comp e P.x _

/-- Exchanging the two chart matrices pulls its ideal back along the plane variable swap. -/
theorem MatrixPoint.exchangeAxes_ideal (P : MatrixPoint R w) (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) :
    (P.exchangeAxes e h).toOperators.ideal = P.toOperators.ideal.comap (swapXY R).toRingHom := by
  ext p
  change p ∈ (P.exchangeAxes e h).toOperators.ideal ↔ swapXY R p ∈ P.toOperators.ideal
  rw [Operators.mem_ideal_iff_orbit_eq_zero, Operators.mem_ideal_iff_orbit_eq_zero,
    P.orbit_exchangeAxes e h]
  constructor
  · intro hz
    funext i
    have he := congrFun hz (e i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using he
  · intro hp
    rw [hp]
    rfl

end QtSelection.Geometry.MonomialChart.Representable

namespace QtSelection.Geometry.MonomialChart.Atlas

open MonomialTangent Replication RowPolynomials Representable Column
open QuadraticChart (swapXY)

universe u

variable (K : Type u) [CommRing K]

private theorem namedPlaneEquiv_comp_planeSwap :
    (namedPlaneEquiv K).toAlgHom.comp (planeSwap K).toAlgHom =
      (swapXY K).comp (namedPlaneEquiv K).toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · have h : planeSwap K (X (0 : Fin 2)) = X 1 := by
      rw [planeSwap, renameEquiv_apply, rename_X]
      rfl
    change namedPlaneEquiv K (planeSwap K (X (0 : Fin 2))) = _
    rw [h, namedPlaneEquiv_X_one]
    change _ = swapXY K (namedPlaneEquiv K (X (0 : Fin 2)))
    rw [namedPlaneEquiv_X_zero, QuadraticChart.swapXY_X_x]
  · have h : planeSwap K (X (1 : Fin 2)) = X 0 := by
      rw [planeSwap, renameEquiv_apply, rename_X]
      rfl
    change namedPlaneEquiv K (planeSwap K (X (1 : Fin 2))) = _
    rw [h, namedPlaneEquiv_X_zero]
    change _ = swapXY K (namedPlaneEquiv K (X (1 : Fin 2)))
    rw [namedPlaneEquiv_X_one, QuadraticChart.swapXY_X_y]

theorem namedDiagramAffineFamily_comap_swapXY (μ : YoungDiagram) :
    (namedDiagramAffineFamily K μ).ideal.comap (swapXY K).toRingHom =
      (namedDiagramAffineFamily K μ.transpose).ideal := by
  let e := namedPlaneEquiv K
  have mem_map (ν : YoungDiagram) (p : MvPolynomial (Fin 2) K) :
      e p ∈ (diagramIdeal K ν).map e.toRingHom ↔ p ∈ diagramIdeal K ν := by
    change p ∈ ((diagramIdeal K ν).map e.toRingHom).comap e.toRingHom ↔ _
    rw [(diagramIdeal K ν).comap_map_of_bijective e.toRingHom e.bijective]
  ext x
  obtain ⟨p, rfl⟩ := e.surjective x
  change swapXY K (e p) ∈ (namedDiagramAffineFamily K μ).ideal ↔
    e p ∈ (namedDiagramAffineFamily K μ.transpose).ideal
  have h : swapXY K (e p) = e (planeSwap K p) :=
    (DFunLike.congr_fun (namedPlaneEquiv_comp_planeSwap K) p).symm
  rw [h, namedDiagramAffineFamily_ideal, namedDiagramAffineFamily_ideal, mem_map, mem_map]
  simpa only [YoungDiagram.transpose_transpose] using planeSwap_mem_diagramIdeal K μ.transpose p

variable (k : Type u) [Field k]

/-- The transpose chart map carries the actual monomial point to that of the transposed diagram. -/
theorem monomialChartPoint_comp_ferrersTransposeChartAlgEquiv (μ : YoungDiagram) :
    (monomialChartPoint (K := k) k μ).comp
      (ferrersTransposeChartAlgEquiv k (diagramFerrersIndex μ)).toAlgHom =
    monomialChartPointOfCard k μ.transpose (YoungDiagram.card_transpose μ) := by
  let D : FerrersIndex.{u} μ.card := diagramFerrersIndex μ
  let p := monomialChartPoint (K := k) k μ
  let e := ferrersTransposeBasisEquiv D
  let he := ferrersWords_transposeBasisEquiv D
  apply homEquivChartIdeal.injective
  apply Subtype.ext
  change (pointOfHom (p.comp (axisExchangeChartHom k e he))).toOperators.ideal = _
  rw [pointOfHom_comp_axisExchangeChartHom, MatrixPoint.exchangeAxes_ideal]
  change (homEquivChartIdeal p).val.comap (swapXY k).toRingHom = _
  rw [monomialChartPoint_ideal, namedDiagramAffineFamily_comap_swapXY]
  exact (monomialChartPointOfCard_ideal k μ.transpose (YoungDiagram.card_transpose μ)).symm

end QtSelection.Geometry.MonomialChart.Atlas
