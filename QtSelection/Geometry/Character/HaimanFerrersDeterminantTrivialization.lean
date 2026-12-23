import QtSelection.Geometry.Canonical.SchemeModuleTensorUnit
import QtSelection.Geometry.Character.HaimanFerrersProjective
import QtSelection.Geometry.Cohomology.SchemeStructureGlobalSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualGlobalDeterminant

/-!
# Trivialization of the larger determinant in the localized Haiman diagram
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Scheme.Modules
open scoped MonoidalCategory

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

local notation "O[" W "]" => SheafOfModules.unit (W).ringCatSheaf

set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "j" => ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "L" => hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
local notation "Y" => haimanFerrersOrdered K E T
local notation "q₂" => isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "g" => orderedNestedFirstToLarge K k ≫ q₂
local notation "r" => Spec.algebraMap A T
local notation "t" => pullback.fst (r ≫ j) g ≫ r
local notation "p" => haimanFerrersToOrdinary K E T
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "P" => Scheme.Modules.pushforward p ⋙ Scheme.Modules.pushforward i
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1))

/-- The prescribed basis of the universal Ferrers family trivializes its
dual determinant on the entire chart. -/
def largerFerrersDeterminantDualTrivialization :
    largerFerrersDeterminantDualSheaf K k E ≅ O[Spec (CommRingCat.of A)] := by
  let I := homEquivChartIdeal (AlgHom.id K A)
  let M := MvPolynomial QuadraticChart.PlaneVar A ⧸ I.val
  let b : Module.Basis (Fin ((k + 1) + 1)) A M := (Classical.choose I.property).reindex Equiv.ulift
  let e : (⋀[A]^((k + 1) + 1) M) ≃ₗ[A] A :=
    (QtSelection.Algebra.topExteriorBasis b).equivFun.trans (LinearEquiv.funUnique Unit A A)
  let d := (Module.Dual.congr e).trans (LinearMap.ringLmapEquivSelf A A A)
  exact (tilde.functor (CommRingCat.of A)).mapIso d.toModuleIso ≪≫ tildeSelf

variable (T : Type u) [CommRing T] [Algebra (CoordinateRing K (ferrersWords E)) T]

local notation "b" => pullback.snd (r ≫ j) g ≫ g
local notation "G" => (Scheme.Modules.pullback b).obj L

/-- The actual larger determinant pulled to the ordered nested source is
trivial, through its pullback from the larger Ferrers basis. -/
def haimanFerrersOrderedDeterminantTrivialization : G ≅ O[Y] := by
  have hb : b = t ≫ j :=
    (pullback.condition (f := r ≫ j) («g» := g)).symm.trans (Category.assoc _ _ _).symm
  let eJ : (Scheme.Modules.pullback j).obj L ≅ O[Spec (CommRingCat.of A)] :=
    (Scheme.Modules.restrictFunctorIsoPullback j).symm.app L ≪≫
      largerFerrersGlobalDeterminantRestrictIso K k E ≪≫ largerFerrersDeterminantDualTrivialization K E
  exact (Scheme.Modules.pullbackCongr hb).app L ≪≫ (Scheme.Modules.pullbackComp t j).symm.app L ≪≫
    (Scheme.Modules.pullback t).mapIso eJ ≪≫ schemeModulePullbackUnitIso t

variable [Algebra K T] [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

/-- The larger determinant twisted direct image identifies with the
structure direct image in the actual projective diagram. -/
def haimanFerrersProjectiveDeterminantTrivialization : (P).obj G ≅ (P).obj (O[Y]) :=
  (P).mapIso (haimanFerrersOrderedDeterminantTrivialization K E T)

/-- Trivialization on the projective ambient intertwines multiplication
by every regular function on the actual ordered source. -/
theorem haimanFerrersProjectiveDeterminantTrivialization_naturality (a : Γ(Y, ⊤)) :
    (P).map (schemeModuleGlobalScalar G a) ≫ (haimanFerrersProjectiveDeterminantTrivialization K E T).hom =
      (haimanFerrersProjectiveDeterminantTrivialization K E T).hom ≫
        (P).map (schemeModuleGlobalScalar (O[Y]) a) := by
  change (P).map (schemeModuleGlobalScalar G a) ≫ (P).map _ = (P).map _ ≫ (P).map _
  rw [← Functor.map_comp, ← Functor.map_comp, schemeModuleGlobalScalar_naturality]

end QtSelection.Geometry.Character
