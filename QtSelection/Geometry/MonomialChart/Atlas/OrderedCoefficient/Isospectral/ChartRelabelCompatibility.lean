import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberSchemeRelabel
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Distinct

/-!
# Relabelling on isospectral charts and on the distinct locus
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ}

private theorem orderedCoordinateDifference_relabel_mem (x : orderedPointSpace S n)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) (i j : OrderedLabel.{u} n) (b : Bool) :
    orderedCoordinateDifference S i j b ∈ (orderedPointRelabel S σ x).asIdeal ↔
      orderedCoordinateDifference S (σ i) (σ j) b ∈ x.asIdeal := by
  let renameLabels := MvPolynomial.rename (R := S) (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2))
  change renameLabels (orderedCoordinateDifference S i j b) ∈ x.asIdeal ↔ _
  simp only [renameLabels, orderedCoordinateDifference, map_sub, MvPolynomial.rename_X]

/-- Relabelling preserves the actual open of distinct ordered points. -/
theorem orderedPointRelabel_mem_distinct_iff (x : orderedPointSpace S n)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedPointRelabel S σ x ∈ orderedDistinctOpen S n ↔ x ∈ orderedDistinctOpen S n := by
  rw [mem_orderedDistinctOpen_iff, mem_orderedDistinctOpen_iff]
  constructor
  · intro h i j hij
    have h' := h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    simpa only [orderedCoordinateDifference_relabel_mem S x σ (σ.symm i) (σ.symm j) false,
      orderedCoordinateDifference_relabel_mem S x σ (σ.symm i) (σ.symm j) true,
      Equiv.apply_symm_apply] using h'
  · intro h i j hij
    rw [orderedCoordinateDifference_relabel_mem S x σ i j false,
      orderedCoordinateDifference_relabel_mem S x σ i j true]
    exact h (σ i) (σ j) (σ.injective.ne hij)

variable (D : FerrersIndex.{u} n)

local notation "Chart" => CoordinateRing S (ferrersWords D)
local notation "chartRelabel" σ => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (reducedOrderedChartRelabel S D σ)))

private theorem orderedProjectionRingHom_comp_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (reducedOrderedChartRelabel S D σ).toRingHom.comp (orderedProjectionRingHom S D) =
      (orderedProjectionRingHom S D).comp
        (MvPolynomial.rename (R := S) (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2))).toRingHom := by
  apply RingHom.ext
  intro p
  change reducedOrderedChartRelabel S D σ (Ideal.Quotient.mk _ (orderedChartPointHom S D p)) = _
  rw [reducedOrderedChartRelabel_mk, orderedChartRingRelabel_point]
  rfl

variable [Algebra ℚ S]

/-- Relabelling a reduced chart relabels its actual ordered-point projection. -/
theorem isospectralChartInclusion_relabel_toOrderedPoints (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    ((chartRelabel σ) ≫ isospectralChartInclusion S hn D) ≫ isospectralToOrderedPoints S hn =
      (isospectralChartInclusion S hn D ≫ isospectralToOrderedPoints S hn) ≫ orderedPointRelabel S σ := by
  let r := chartRelabel σ
  let q := Spec.map (CommRingCat.ofHom (orderedProjectionRingHom S D))
  let o := isospectralChartInclusion S hn D ≫ isospectralToOrderedPoints S hn
  let s := orderedPointRelabel S σ
  have hIo : o = q := isospectralChartInclusion_toOrderedPoints S D hn
  calc
    _ = r ≫ o := Category.assoc _ _ _
    _ = r ≫ q := congrArg (r ≫ ·) hIo
    _ = q ≫ s := by
      dsimp only [r, q, s]
      rw [orderedPointRelabel, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, orderedProjectionRingHom_comp_relabel]
    _ = o ≫ s := congrArg (· ≫ s) hIo.symm

variable (K : Type u) [Field K] [Algebra ℚ K] (E : FerrersIndex.{u} n) (hn : 0 < n)

/-- Relabelling on a reduced chart preserves the distinct locus of the actual isospectral scheme. -/
theorem isospectralChartInclusion_relabel_mem_distinct_iff (σ : Equiv.Perm (OrderedLabel.{u} n))
    (p : Spec (CommRingCat.of (reducedOrderedChartRing K E))) :
    isospectralChartInclusion K hn E
        (Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel K E σ).toRingHom) p) ∈
          isospectralDistinctOpen K hn ↔
        isospectralChartInclusion K hn E p ∈ isospectralDistinctOpen K hn := by
  let x := isospectralChartInclusion K hn E p
  let y := isospectralChartInclusion K hn E
    (Spec.map (CommRingCat.ofHom (reducedOrderedChartRelabel K E σ).toRingHom) p)
  change isospectralToOrderedPoints K hn y ∈ orderedDistinctOpen K n ↔
    isospectralToOrderedPoints K hn x ∈ orderedDistinctOpen K n
  have he : isospectralToOrderedPoints K hn y =
      orderedPointRelabel K σ (isospectralToOrderedPoints K hn x) :=
    congrArg (fun f : Spec (CommRingCat.of (reducedOrderedChartRing K E)) ⟶ orderedPointSpace K n ↦ f p)
      (isospectralChartInclusion_relabel_toOrderedPoints K E hn σ)
  rw [he]
  exact orderedPointRelabel_mem_distinct_iff K _ σ

end QtSelection.Geometry.MonomialChart.Atlas
