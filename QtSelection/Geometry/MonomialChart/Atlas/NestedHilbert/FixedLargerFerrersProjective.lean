import QtSelection.Geometry.AffineFamily.ProjectiveVariableReindex
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerFerrersOpen
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerProjective

/-!
# The ordinary nested scheme in projective space over a Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (S : Type u) [CommRing S] {n : ℕ} (E : FerrersIndex.{u} (n + 1))

local notation "A" => CoordinateRing S (ferrersWords E)
local notation "G" => ferrersLargerUniversalFamily S E

set_option quotPrecheck false
set_option hygiene false
local notation "GT" => AffineFamily.baseChange (algebraMap A T) G
local notation "Y" => fixedLargerNested S T GT
local notation "p" => fixedLargerNestedToBase S T GT
set_option hygiene true

variable (T : Type u) [CommRing T] [Algebra S T]
  [Algebra (CoordinateRing S (ferrersWords E)) T]
  [IsScalarTower S (CoordinateRing S (ferrersWords E)) T]

private def ferrersLargerFamilyBaseChangeBasis :
    Module.Basis (ULift.{u} (Fin (n + 1))) T (Plane (R := T) ⧸ (GT).ideal) :=
  let b := (homEquivChartIdeal (AlgHom.id S A)).basis
  (b.baseChange T).map (quotientBaseChangeEquiv (S := T) (G).ideal).toLinearEquiv

/-- The actual ordinary nested incidence over a change of coefficients of
the larger Ferrers chart embeds in the projective space used for the
twist and trace computations. -/
def ferrersFixedLargerNestedToProjective : Y ⟶ Canonical.projectiveSpace T n :=
  fixedLargerNestedToProjective S T GT (ferrersLargerFamilyBaseChangeBasis S E T) ≫
    (polynomialProjectiveReindex T Equiv.ulift).hom

instance ferrersFixedLargerNestedToProjective_isClosedImmersion :
    IsClosedImmersion (ferrersFixedLargerNestedToProjective S E T) := by
  unfold ferrersFixedLargerNestedToProjective
  infer_instance

omit [IsScalarTower S A T] in
@[reassoc]
theorem ferrersFixedLargerNestedToProjective_comp_toBase :
    ferrersFixedLargerNestedToProjective S E T ≫ Canonical.projectiveSpaceToSpec T n = p := by
  rw [ferrersFixedLargerNestedToProjective, Category.assoc, ← polynomialProjectiveToBase_fin,
    polynomialProjectiveReindex_hom_overBase, fixedLargerNestedToProjective_overBase]

/-- Projective presentation after any scalar extension of the larger chart,
including localization at a maximal ideal. Its projection is the second
projection of the actual scheme pullback. -/
def ferrersOrdinaryNestedPullbackToProjective :
    pullback (Spec.algebraMap A T) (fixedLargerNestedToBase S A G) ⟶ Canonical.projectiveSpace T n :=
  (fixedLargerNestedBaseChangeIso S A T G).inv ≫ ferrersFixedLargerNestedToProjective S E T

instance ferrersOrdinaryNestedPullbackToProjective_isClosedImmersion :
    IsClosedImmersion (ferrersOrdinaryNestedPullbackToProjective S E T) := by
  unfold ferrersOrdinaryNestedPullbackToProjective
  infer_instance

@[reassoc]
theorem ferrersOrdinaryNestedPullbackToProjective_comp_toBase :
    ferrersOrdinaryNestedPullbackToProjective S E T ≫ Canonical.projectiveSpaceToSpec T n =
      pullback.fst (Spec.algebraMap A T) (fixedLargerNestedToBase S A G) := by
  rw [ferrersOrdinaryNestedPullbackToProjective, Category.assoc,
    ferrersFixedLargerNestedToProjective_comp_toBase S E T,
    ← fixedLargerNestedBaseChangeIso_hom_fst S A T G, Iso.inv_hom_id_assoc]

end QtSelection.Geometry.MonomialChart.Atlas
