import QtSelection.Geometry.RowPolynomial.CycleForm
import QtSelection.Geometry.MonomialChart.Atlas.AffinePoint
import PartitionDivision.TauCeti.Combinatorics.Young.OfRowLens

/-!
# The Ferrers chart of a row family

Renaming the two plane coordinates identifies the standard row basis with
the monomial basis of the corresponding Ferrers diagram.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MvPolynomial
open QuadraticChart (Plane PlaneVar)
open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

variable {R : Type u} [CommRing R] {height : ℕ}

private def rowPlaneVars : Fin 2 ≃ PlaneVar where
  toFun i := if i = 0 then .x else .y
  invFun
    | .x => 0
    | .y => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

/-- Send row-chart coordinates (0,1) to the atlas coordinates (x,y). -/
def namedPlaneEquiv (R : Type u) [CommRing R] : MvPolynomial (Fin 2) R ≃ₐ[R] Plane (R := R) :=
  renameEquiv R rowPlaneVars

@[simp] theorem namedPlaneEquiv_X_zero :
    namedPlaneEquiv R (X 0) = X .x := by
  rw [namedPlaneEquiv, renameEquiv_apply, rename_X]
  rfl

@[simp] theorem namedPlaneEquiv_X_one :
    namedPlaneEquiv R (X 1) = X .y := by
  rw [namedPlaneEquiv, renameEquiv_apply, rename_X]
  rfl

/-- The row-chart ideal with the named coordinates of the Ferrers atlas. -/
def namedIdeal (D : RowPolynomials R height) : Ideal (Plane (R := R)) :=
  D.planeIdeal.map (namedPlaneEquiv R).toRingHom

/-- The corresponding identification of the two plane quotient algebras. -/
def namedQuotientEquiv (D : RowPolynomials R height) :
    (MvPolynomial (Fin 2) R ⧸ D.planeIdeal) ≃ₐ[R] (Plane (R := R) ⧸ D.namedIdeal) :=
  Ideal.quotientEquivAlg D.planeIdeal D.namedIdeal (namedPlaneEquiv R) rfl

/-- The affine family in the named plane represented by a row chart. -/
def namedFamily (D : RowPolynomials R height) {n : ℕ} (hlen : D.length = n) :
    AffineFamily PlaneVar R n := by
  let B := D.planeQuotientBasis.map D.namedQuotientEquiv.toLinearEquiv
  let _ := Module.Free.of_basis B
  let _ := Module.Finite.of_basis B
  refine ⟨D.namedIdeal, inferInstance, inferInstance, ?_⟩
  intro p
  let _ := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis B, Fintype.card_sigma]
  simpa [length] using hlen

private theorem degree_antitone [Nontrivial R] (D : RowPolynomials R height) :
    Antitone (fun i : ℕ ↦ (D.polynomial i).natDegree) := by
  intro i j hij
  exact (D.monic j).natDegree_le_of_dvd (D.monic i).ne_zero (D.dvd_of_le hij)

/-- The diagram given by the degrees of the monic row polynomials. -/
def degreeDiagram [Nontrivial R] (D : RowPolynomials R height) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin height ↦ (D.polynomial i).natDegree)
    (fun _ _ hij ↦ D.degree_antitone hij)

@[simp] theorem rowLen_degreeDiagram [Nontrivial R] (D : RowPolynomials R height) (i : ℕ) :
    D.degreeDiagram.rowLen i = (D.polynomial i).natDegree := by
  by_cases hi : i < height
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi' := Nat.le_of_not_gt hi
    have hz : D.degreeDiagram.rowLen i = 0 :=
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi'
    rw [hz, D.tail_eq_one i hi', Polynomial.natDegree_one]

theorem card_degreeDiagram [Nontrivial R] (D : RowPolynomials R height) :
    D.degreeDiagram.card = D.length :=
  YoungDiagram.card_ofRowLensFin _ _

private theorem row_lt_height_of_cell [Nontrivial R] (D : RowPolynomials R height)
    (c : ↥D.degreeDiagram.cells) : c.val.1 < height := by
  have hc : c.val.2 < D.degreeDiagram.rowLen c.val.1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp c.prop
  by_contra! hi
  rw [D.rowLen_degreeDiagram, D.tail_eq_one _ hi, Polynomial.natDegree_one] at hc
  omega

private def rowCellEquiv [Nontrivial R] (D : RowPolynomials R height) :
    (Σ i : Fin height, Fin (D.polynomial i).natDegree) ≃ ↥D.degreeDiagram.cells where
  toFun c := ⟨(c.1.val, c.2.val), YoungDiagram.mem_iff_lt_rowLen.mpr
    (by rw [D.rowLen_degreeDiagram]; exact c.2.prop)⟩
  invFun c := ⟨⟨c.val.1, D.row_lt_height_of_cell c⟩,
    ⟨c.val.2, by
      rw [← D.rowLen_degreeDiagram]
      exact YoungDiagram.mem_iff_lt_rowLen.mp c.prop⟩⟩
  left_inv := by rintro ⟨i, j⟩; rfl
  right_inv := by rintro ⟨⟨i, j⟩, h⟩; rfl

/-- The Ferrers chart whose monomials are the standard row monomials. -/
def rowFerrersIndex [Nontrivial R] (D : RowPolynomials R height) {n : ℕ}
    (hlen : D.length = n) : FerrersIndex.{u} n := ⟨⟨D.degreeDiagram, D.card_degreeDiagram.trans hlen⟩⟩

theorem hasMonomialBasis_namedFamily [Nontrivial R] (D : RowPolynomials R height) {n : ℕ}
    (hlen : D.length = n) :
    HasMonomialBasis (ferrersWords (D.rowFerrersIndex hlen)) (D.namedFamily hlen).ideal := by
  apply hasMonomialBasis_ferrersWords
  let q := D.namedQuotientEquiv
  refine ⟨(D.planeQuotientBasis.map q.toLinearEquiv).reindex D.rowCellEquiv, ?_⟩
  intro c
  change ↥D.degreeDiagram.cells at c
  change ((D.planeQuotientBasis.map q.toLinearEquiv).reindex D.rowCellEquiv) c =
    Ideal.Quotient.mk D.namedIdeal (word c.val.swap)
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
  let i := D.rowCellEquiv.symm c
  change q (D.planeQuotientBasis ⟨i.1, i.2⟩) = _
  rw [D.planeQuotientBasis_apply]
  change Ideal.Quotient.mk D.namedIdeal
    (namedPlaneEquiv R (X (0 : Fin 2) ^ c.val.2 * X 1 ^ c.val.1)) =
      Ideal.Quotient.mk D.namedIdeal (word c.val.swap)
  rw [map_mul, map_pow, map_pow, namedPlaneEquiv_X_zero, namedPlaneEquiv_X_one]
  rfl

end QtSelection.Geometry.RowPolynomials
