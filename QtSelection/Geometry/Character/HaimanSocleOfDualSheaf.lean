import QtSelection.Geometry.Canonical.AffineLocallyTrivial
import QtSelection.Geometry.Character.HaimanSocleOfDualLine

/-!
# The punctual socle from geometric local trivializations

The affine relative dual line criterion accepts local isomorphisms between
the dual sheaf and the structure sheaf on the actual ordered charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The sheaf of the affine relative dual of an ordered Ferrers chart. -/
def reducedOrderedChartDualSheaf {n : ℕ} (D : FerrersIndex.{u} n) :
    (Spec (CommRingCat.of (reducedOrderedChartRing K D))).Modules :=
  tilde (ModuleCat.of (reducedOrderedChartRing K D)
    (affineAlgebraDual (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)))

/-- Local trivializations of the actual chart dual sheaves give the
one-dimensional punctual socles for the ordered projection. -/
theorem punctualOrderedFiberSocleOne_of_reducedOrderedChartDualSheaves
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn))
    (hLine : ∀ (n : ℕ) (_ : 0 < n) (D : FerrersIndex.{u} n)
      (p : Spec (CommRingCat.of (reducedOrderedChartRing K D))),
      ∃ U : (Spec (CommRingCat.of (reducedOrderedChartRing K D))).Opens, p ∈ U ∧
        Nonempty ((reducedOrderedChartDualSheaf K D).restrict U.ι ≅
          SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    punctualOrderedFiberSocleOne K := by
  apply punctualOrderedFiberSocleOne_of_reducedOrderedChartDualLines K hFlat
  intro n hn D
  let Chart := CoordinateRing K (ferrersWords D)
  let Reduced := reducedOrderedChartRing K D
  let Dual := affineAlgebraDual Chart Reduced
  let : Module.Finite Chart Reduced := reducedOrderedChartRing_finite K D hn
  let : Algebra.FiniteType K Chart := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing Chart := Algebra.FiniteType.isNoetherianRing K Chart
  let : Module.Finite Chart Dual :=
    Module.Finite.equiv (AffineCoinduced.linearEquiv Chart Reduced Chart).symm
  have hFin : Module.Finite Reduced Dual := Module.Finite.of_restrictScalars_finite Chart Reduced Dual
  let A : CommRingCat.{u} := CommRingCat.of Reduced
  let M : ModuleCat.{u} A := ModuleCat.of Reduced Dual
  let hLineD := hLine n hn D
  exact @flat_and_rankAtStalk_one_of_tilde_locallyTrivial A M hFin hLineD

end QtSelection.Geometry.Character
