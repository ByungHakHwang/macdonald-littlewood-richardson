import QtSelection.Geometry.Column.CurvilinearChart
import QtSelection.Geometry.TransposeChart

/-!
# Exchanging the axes of a Ferrers chart
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.MonomialChart

namespace Representable

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {S R T : Type*} [CommRing S] [CommRing R] [CommRing T]
variable {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem axisExchangeWords_symm (e : ι ≃ κ) (h : ∀ i, v (e i) = (w i).swap) :
    ∀ j, w (e.symm j) = (v j).swap := by
  intro j
  simpa only [Equiv.apply_symm_apply, Prod.swap_swap] using
    (congrArg Prod.swap (h (e.symm j))).symm

/-- Exchange the multiplication operators and reindex their monomial basis. -/
def MatrixPoint.exchangeAxes (P : MatrixPoint R w) (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) : MatrixPoint R v where
  x := Matrix.reindexAlgEquiv R R e P.y
  y := Matrix.reindexAlgEquiv R R e P.x
  vector := P.vector ∘ e.symm
  commute := P.commute.symm.map (Matrix.reindexAlgEquiv R R e)
  word_eq j := by
    let f := Matrix.reindexAlgEquiv R R e
    change (f P.y ^ (v j).1 * f P.x ^ (v j).2) *ᵥ (P.vector ∘ e.symm) = Pi.single j 1
    have hv : v j = (w (e.symm j)).swap := by simpa only [Equiv.apply_symm_apply] using h (e.symm j)
    rw [hv, ← map_pow f, ← map_pow f, ← map_mul f]
    change f (P.y ^ (w (e.symm j)).2 * P.x ^ (w (e.symm j)).1) *ᵥ (P.vector ∘ e.symm) = _
    rw [show P.y ^ (w (e.symm j)).2 * P.x ^ (w (e.symm j)).1 =
        P.x ^ (w (e.symm j)).1 * P.y ^ (w (e.symm j)).2 from
      (P.commute.pow_pow _ _).eq.symm]
    change ((P.x ^ (w (e.symm j)).1 * P.y ^ (w (e.symm j)).2).submatrix e.symm e.symm) *ᵥ
      (P.vector ∘ e.symm) = Pi.single j 1
    rw [Matrix.submatrix_mulVec_equiv]
    have he : (P.vector ∘ e.symm) ∘ e = P.vector := by ext i; simp
    rw [Equiv.symm_symm, he, P.word_eq]
    funext k
    change (Pi.single (e.symm j) (1 : R) : ι → R) (e.symm k) = (Pi.single j (1 : R) : κ → R) k
    by_cases hk : k = j
    · subst k
      simp
    · rw [Pi.single_eq_of_ne (e.symm.injective.ne hk), Pi.single_eq_of_ne hk]

theorem MatrixPoint.exchangeAxes_symm_exchangeAxes (P : MatrixPoint R w) (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) :
    (P.exchangeAxes e h).exchangeAxes e.symm (axisExchangeWords_symm e h) = P := by
  apply MatrixPoint.ext_data
  · ext i j
    change P.x (e.symm (e i)) (e.symm (e j)) = _
    simp
  · ext i j
    change P.y (e.symm (e i)) (e.symm (e j)) = _
    simp
  · funext i
    change P.vector (e.symm (e i)) = _
    simp

theorem MatrixPoint.map_exchangeAxes (P : MatrixPoint R w) (f : R →+* T) (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) :
    (P.exchangeAxes e h).map f = (P.map f).exchangeAxes e h := by
  apply MatrixPoint.ext_data
  · ext i j
    rfl
  · ext i j
    rfl
  · rfl

/-- Pull back chart coordinates by exchanging the axes. -/
def axisExchangeChartHom (S : Type*) [CommRing S] (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) : CoordinateRing S v →ₐ[S] CoordinateRing S w :=
  homOfPoint ((pointOfHom (AlgHom.id S (CoordinateRing S w))).exchangeAxes e h)

theorem pointOfHom_comp_axisExchangeChartHom [Algebra S R]
    (f : CoordinateRing S w →ₐ[S] R) (e : ι ≃ κ) (h : ∀ i, v (e i) = (w i).swap) :
    pointOfHom (f.comp (axisExchangeChartHom S e h)) = (pointOfHom f).exchangeAxes e h := by
  rw [pointOfHom_comp, axisExchangeChartHom, pointOfHom_homOfPoint,
    MatrixPoint.map_exchangeAxes, ← pointOfHom_comp, AlgHom.comp_id]

private theorem axisExchangeChartHom_comp_symm (S : Type*) [CommRing S] (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) :
    (axisExchangeChartHom S e h).comp (axisExchangeChartHom S e.symm (axisExchangeWords_symm e h)) =
      AlgHom.id S (CoordinateRing S w) := by
  apply homEquivMatrixPoint.injective
  change pointOfHom (_ : CoordinateRing S w →ₐ[S] CoordinateRing S w) = _
  rw [pointOfHom_comp_axisExchangeChartHom, axisExchangeChartHom, pointOfHom_homOfPoint,
    MatrixPoint.exchangeAxes_symm_exchangeAxes]
  rfl

/-- Two charts with their coordinates exchanged have isomorphic coordinate rings. -/
def axisExchangeChartAlgEquiv (S : Type*) [CommRing S] (e : ι ≃ κ)
    (h : ∀ i, v (e i) = (w i).swap) : CoordinateRing S v ≃ₐ[S] CoordinateRing S w :=
  AlgEquiv.ofAlgHom (axisExchangeChartHom S e h)
    (axisExchangeChartHom S e.symm (axisExchangeWords_symm e h))
    (axisExchangeChartHom_comp_symm S e h)
    (axisExchangeChartHom_comp_symm S e.symm (axisExchangeWords_symm e h))

end Representable

namespace Atlas

open Representable

universe u

variable {n : ℕ}

/-- The chart index of the transposed Ferrers diagram. -/
abbrev ferrersTransposeIndex (D : FerrersIndex.{u} n) : FerrersIndex.{u} n :=
  ⟨⟨D.down.val.transpose, by simpa only [YoungDiagram.card_transpose] using D.down.property⟩⟩

private def transposeCells (μ : YoungDiagram) : μ.cells ≃ μ.transpose.cells where
  toFun c := ⟨c.val.swap, by
    change c.val.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose, Prod.swap_swap]
    exact c.property⟩
  invFun c := ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.property⟩
  left_inv c := Subtype.ext (Prod.swap_swap c.val)
  right_inv c := Subtype.ext (Prod.swap_swap c.val)

private def cellIndex (D : FerrersIndex.{u} n) : ULift.{u} (Fin n) ≃ D.down.val.cells :=
  ((Fintype.equivFinOfCardEq
    (show Fintype.card ↥D.down.val.cells = n by simpa [YoungDiagram.card] using D.down.property)).trans
      Equiv.ulift.symm).symm

/-- Match the standard basis of a chart with the transposed cells. -/
def ferrersTransposeBasisEquiv (D : FerrersIndex.{u} n) : Equiv.Perm (ULift.{u} (Fin n)) :=
  (cellIndex D).trans ((transposeCells D.down.val).trans (cellIndex (ferrersTransposeIndex D)).symm)

theorem ferrersWords_transposeBasisEquiv (D : FerrersIndex.{u} n) (i : ULift.{u} (Fin n)) :
    ferrersWords (ferrersTransposeIndex D) (ferrersTransposeBasisEquiv D i) = (ferrersWords D i).swap := by
  let e := cellIndex (ferrersTransposeIndex D)
  let j : (ferrersTransposeIndex D).down.val.cells := transposeCells D.down.val (cellIndex D i)
  change (e (e.symm j)).val.swap = j.val.swap
  exact congrArg (fun c : ↥(ferrersTransposeIndex D).down.val.cells ↦ c.val.swap) (e.apply_symm_apply j)

/-- Exchange the axes of a Ferrers chart and its transpose. -/
def ferrersTransposeChartAlgEquiv (S : Type*) [CommRing S] (D : FerrersIndex.{u} n) :
    CoordinateRing S (ferrersWords (ferrersTransposeIndex D)) ≃ₐ[S] CoordinateRing S (ferrersWords D) :=
  axisExchangeChartAlgEquiv S (ferrersTransposeBasisEquiv D) (ferrersWords_transposeBasisEquiv D)

end Atlas

end QtSelection.Geometry.MonomialChart

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable

universe u

/-- The actual Ferrers index with a single horizontal row. -/
abbrev curvilinearRowIndex (n : ℕ) : FerrersIndex.{u} n :=
  ferrersTransposeIndex (curvilinearColumnIndex n)

/-- The two opposite curvilinear chart rings are identified by interchanging axes. -/
def curvilinearRowToColumnChartAlgEquiv (S : Type u) [CommRing S] (n : ℕ) :
    CoordinateRing S (ferrersWords (curvilinearRowIndex.{u} n)) ≃ₐ[S]
      CoordinateRing S (ferrersWords (curvilinearColumnIndex.{u} n)) :=
  ferrersTransposeChartAlgEquiv S (curvilinearColumnIndex n)

end QtSelection.Geometry.Column
