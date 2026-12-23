import QtSelection.Geometry.IdealTangent.Containment
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.UniversalProperty

/-!
# Pointed first-order morphisms into the nested Hilbert incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (K : Type u) [Field K] {n m : ℕ}
  (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m)


private abbrev containedTangentFamilies :=
  {p : F.TangentFibre × G.TangentFibre // p.2.val.ideal ≤ p.1.val.ideal}


end QtSelection.Geometry.MonomialChart.Atlas
