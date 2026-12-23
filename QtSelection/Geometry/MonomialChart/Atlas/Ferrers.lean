import QtSelection.Geometry.MonomialChart.Atlas.Glue
import QtSelection.Geometry.MonomialChart.OpenFamily

/-!
# The fixed-length Ferrers atlas

At positive length, the constant monomial occurs in every Ferrers diagram.
Reindex each diagram's cells by `Fin n` to use the chart and overlap
constructions with the same index type throughout.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

/-- Ferrers diagrams with exactly `n` cells. -/
abbrev FerrersIndex (n : ℕ) := ULift.{u} {D : YoungDiagram // D.card = n}

private def ferrersCellEquiv {n : ℕ} (D : FerrersIndex.{u} n) :
    ↥D.down.val.cells ≃ ULift.{u} (Fin n) :=
  (Fintype.equivFinOfCardEq
    (show Fintype.card ↥D.down.val.cells = n by simpa [YoungDiagram.card] using D.down.property)).trans
      Equiv.ulift.symm

/-- Enumerate the monomial words of a Ferrers diagram by its cell count. -/
def ferrersWords {n : ℕ} (D : FerrersIndex.{u} n) : ULift.{u} (Fin n) → ℕ × ℕ :=
  fun i ↦ ((ferrersCellEquiv D).symm i).val.swap

theorem ferrersWords_hasOne {n : ℕ} (hn : 0 < n) (D : FerrersIndex.{u} n) :
    ∃ i, ferrersWords D i = (0, 0) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (D.down.property.symm ▸ hn)
  have hOrigin : (0, 0) ∈ D.down.val.cells :=
    D.down.val.up_left_mem (Nat.zero_le a) (Nat.zero_le b) hab
  obtain ⟨i, hi⟩ := (ferrersCellEquiv D).symm.surjective ⟨(0, 0), hOrigin⟩
  exact ⟨i, congrArg (fun c : ↥D.down.val.cells ↦ c.val.swap) hi⟩

theorem hasMonomialBasis_ferrersWords {n : ℕ} {R : Type u} [CommRing R]
    (D : FerrersIndex.{u} n) {I : Ideal (QuadraticChart.Plane (R := R))}
    (h : HasMonomialBasis (fun c : ↥D.down.val.cells ↦ c.val.swap) I) :
    HasMonomialBasis (ferrersWords D) I := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B.reindex (ferrersCellEquiv D), fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  exact hB ((ferrersCellEquiv D).symm i)

/-- The scheme obtained by gluing the Ferrers charts of positive colength `n`. -/
abbrev ferrersScheme (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n) : Scheme.{u} :=
  glued S ferrersWords (ferrersWords_hasOne hn)

/-- The structural morphism of the Ferrers scheme. -/
abbrev ferrersToBase (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n) :
    ferrersScheme S hn ⟶ Spec (CommRingCat.of S) :=
  gluedToBase S ferrersWords (ferrersWords_hasOne hn)

/-- A chart inclusion indexed by a Ferrers diagram of colength `n`. -/
abbrev ferrersChartInclusion (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)
    (D : FerrersIndex.{u} n) :
    chart S (ferrersWords D) ⟶ ferrersScheme S hn :=
  chartInGlued S ferrersWords (ferrersWords_hasOne hn) D

end QtSelection.Geometry.MonomialChart.Atlas
