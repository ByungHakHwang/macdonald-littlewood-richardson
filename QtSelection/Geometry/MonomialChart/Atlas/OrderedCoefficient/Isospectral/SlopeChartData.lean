import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SlopeCover

/-!
# Algebraic data of an affine isospectral slope chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable CycleForm

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ} (h : 0 < n + m)

/-- The coordinate ring of an affine member of the slope cover. -/
abbrev IsospectralSlopeChartRing (i : IsospectralSlopeChart S h) : Type u :=
  (isospectralSlopeCover S h).X i

instance (i : IsospectralSlopeChart S h) : Algebra S (IsospectralSlopeChartRing S h i) :=
  ((isospectralSlopeChartOrderedCoordinates S h i).comp
    (algebraMap S (OrderedCoordinateRing S (n + m)))).toAlgebra

instance (i : IsospectralSlopeChart S h) : IsReduced (IsospectralSlopeChartRing S h i) := by
  change _root_.IsReduced Γ((isospectralBlocksSeparatedOpen S h : Scheme), i.openSet)
  exact AlgebraicGeometry.IsReduced.component_reduced i.openSet

@[reassoc (attr := simp)]
theorem isospectralSlopeChartToIsospectral_comp_toBase (i : IsospectralSlopeChart S h) :
    isospectralSlopeChartToIsospectral S h i ≫ isospectralToBase S h =
      Spec.algebraMap S (IsospectralSlopeChartRing S h i) := by
  let a := isospectralSlopeChartToIsospectral S h i
  let f := Spec.preimage (a ≫ isospectralToOrderedPoints S h)
  change a ≫ isospectralToBase S h =
    Spec.map (CommRingCat.ofHom (f.hom.comp (algebraMap S (OrderedCoordinateRing S (n + m)))))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  change _ = Spec.map f ≫ orderedPointToBase S (n + m)
  rw [Spec.map_preimage]
  exact ((Category.assoc a _ _).trans
    (congrArg (a ≫ ·) (isospectralToOrderedPoints_comp_toBase S h))).symm

private theorem isospectralSlopeChartToFerrersChart_over_base (i : IsospectralSlopeChart S h) :
    isospectralSlopeChartToFerrersChart S h i ≫ chartToBase S (ferrersWords i.diagram) =
      Spec.algebraMap S (IsospectralSlopeChartRing S h i) := by
  rw [← chartInGlued_comp_gluedToBase S ferrersWords (ferrersWords_hasOne h) i.diagram]
  change isospectralSlopeChartToFerrersChart S h i ≫
    ferrersChartInclusion S h i.diagram ≫ ferrersToBase S h = _
  rw [isospectralSlopeChartToFerrersChart_comp_inclusion_assoc]
  exact isospectralSlopeChartToIsospectral_comp_toBase S h i

/-- The `S`-algebra map expressing the Hilbert family in its Ferrers chart. -/
def isospectralSlopeChartFerrersPoint (i : IsospectralSlopeChart S h) :
    CoordinateRing S (ferrersWords i.diagram) →ₐ[S] IsospectralSlopeChartRing S h i :=
  Spec.homEquivAlgHom ⟨isospectralSlopeChartToFerrersChart S h i,
    isospectralSlopeChartToFerrersChart_over_base S h i⟩

theorem isospectralSlopeChartToIsospectral_comp_toHilbert (i : IsospectralSlopeChart S h) :
    isospectralSlopeChartToIsospectral S h i ≫ isospectralToHilbert S h =
      Spec.map (CommRingCat.ofHom (isospectralSlopeChartFerrersPoint S h i).toRingHom) ≫
        ferrersChartInclusion S h i.diagram := by
  have hMap : Spec.map (CommRingCat.ofHom (isospectralSlopeChartFerrersPoint S h i).toRingHom) =
      isospectralSlopeChartToFerrersChart S h i :=
    congrArg Subtype.val ((Spec.homEquivAlgHom (R := S)
      (A := CoordinateRing S (ferrersWords i.diagram)) (B := IsospectralSlopeChartRing S h i)).symm_apply_apply
      ⟨isospectralSlopeChartToFerrersChart S h i, isospectralSlopeChartToFerrersChart_over_base S h i⟩)
  rw [hMap, isospectralSlopeChartToFerrersChart_comp_inclusion]

/-- The first block of labels in the slope chart's coordinate ring. -/
abbrev isospectralSlopeChartFirstBlock (i : IsospectralSlopeChart S h) :
    OrderedLabel.{u} n → IsospectralSlopeChartRing S h i × IsospectralSlopeChartRing S h i :=
  orderedFirstBlockBy S (isospectralSlopeChartOrderedCoordinates S h i)

/-- The second block of labels in the slope chart's coordinate ring. -/
abbrev isospectralSlopeChartSecondBlock (i : IsospectralSlopeChart S h) :
    OrderedLabel.{u} m → IsospectralSlopeChartRing S h i × IsospectralSlopeChartRing S h i :=
  orderedSecondBlockBy S (isospectralSlopeChartOrderedCoordinates S h i)

theorem isospectralSlopeChartToIsospectral_comp_toOrderedPoints (i : IsospectralSlopeChart S h) :
    isospectralSlopeChartToIsospectral S h i ≫ isospectralToOrderedPoints S h =
      orderedPointOf S (orderedAppend (isospectralSlopeChartFirstBlock S h i)
        (isospectralSlopeChartSecondBlock S h i)) := by
  let g : OrderedCoordinateRing S (n + m) →ₐ[S] IsospectralSlopeChartRing S h i :=
    { __ := isospectralSlopeChartOrderedCoordinates S h i
      commutes' := fun _ ↦ rfl }
  have hEval : orderedPointEval S (orderedAppend (isospectralSlopeChartFirstBlock S h i)
      (isospectralSlopeChartSecondBlock S h i)) = g := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨j⟩, b⟩
    refine Fin.addCases ?_ ?_ j
    · intro a
      cases b <;> simp [orderedPointEval, orderedAppend, orderedFirstBlockBy, g]
    · intro a
      cases b <;> simp [orderedPointEval, orderedAppend, orderedSecondBlockBy, g]
  unfold orderedPointOf
  rw [hEval]
  exact (Spec.map_preimage _).symm

/-- In chart coordinates, the separating slope gives unit differences of the pencil values. -/
theorem isUnit_isospectralSlopeChart_pencilValue_sub (i : IsospectralSlopeChart S h)
    (j : OrderedLabel.{u} n) (k : OrderedLabel.{u} m) :
    IsUnit (pencilValue (algebraMap S (IsospectralSlopeChartRing S h i) (algebraMap ℚ S i.slope))
      (isospectralSlopeChartFirstBlock S h i j) -
      pencilValue (algebraMap S (IsospectralSlopeChartRing S h i) (algebraMap ℚ S i.slope))
        (isospectralSlopeChartSecondBlock S h i k)) := by
  have hu := isUnit_isospectralSlopeChart_crossDifference S h i j k
  rw [map_orderedPencilCrossDifference] at hu
  exact hu

end QtSelection.Geometry.MonomialChart.Atlas
