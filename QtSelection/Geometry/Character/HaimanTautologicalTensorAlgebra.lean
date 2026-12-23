import QtSelection.Geometry.Character.HaimanTautologicalProduct

/-!
# The quotient of the tautological tensor algebra sheaf
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

universe u

private def directImageStructureRing {X B : Scheme.{u}} (p : X ⟶ B) :
    TopCat.Sheaf CommRingCat.{u} B :=
  ((TopologicalSpace.Opens.map p.base).sheafPushforwardContinuous _ _ _).obj X.sheaf

private def directImageStructureAlgebra {X B : Scheme.{u}} (p : X ⟶ B) : Under B.sheaf :=
  Under.mk (Y := directImageStructureRing p) ⟨p.c⟩

private def directImageStructureAlgebraMap {X Y B : Scheme.{u}} {f : X ⟶ B}
    (g : X ⟶ Y) (p : Y ⟶ B) (h : g ≫ p = f) :
    directImageStructureAlgebra p ⟶ directImageStructureAlgebra f := by
  subst f
  exact Under.homMk ⟨Functor.whiskerLeft (TopologicalSpace.Opens.map p.base).op g.c⟩ rfl

private theorem directImageStructureAlgebraMap_surjective {X Y B : Scheme.{u}} {f : X ⟶ B}
    (g : X ⟶ Y) (p : Y ⟶ B) (h : g ≫ p = f) [IsClosedImmersion g] [IsAffineHom p]
    (U : B.Opens) (hU : IsAffineOpen U) :
    Function.Surjective ((directImageStructureAlgebraMap g p h).right.hom.app (op U)) := by
  subst f
  exact g.app_surjective _ (hU.preimage p)

variable (S : Type u) [CommRing S] [Algebra ℚ S] (k : ℕ)

local notation "P" => hilbertLabelledTautologicalProduct S k
local notation "q" => isospectralToLabelledTautologicalProduct S k
local notation "H" => hilbertScheme S (k + 1)

/-- The algebra sheaf of the labelled product over the Hilbert scheme. Its
Ferrers chart presentation is the tensor coproduct of the tautological algebras. -/
def hilbertLabelledTautologicalTensorAlgebra : Under (H).sheaf :=
  directImageStructureAlgebra (P).hom

/-- The actual direct image of the isospectral structure sheaf as an algebra. -/
def hilbertIsospectralStructureAlgebra : Under (H).sheaf :=
  directImageStructureAlgebra (isospectralToHilbert S (Nat.succ_pos k))

/-- Evaluation at all labels gives a morphism of Hilbert scheme algebra sheaves. -/
def hilbertLabelledTautologicalTensorAlgebraQuotient :
    hilbertLabelledTautologicalTensorAlgebra S k ⟶ hilbertIsospectralStructureAlgebra S k :=
  directImageStructureAlgebraMap (q).left (P).hom (Over.w (q))

/-- The native quotient is surjective on every affine section ring. -/
theorem hilbertLabelledTautologicalTensorAlgebraQuotient_surjective (U : (H).Opens)
    (hU : IsAffineOpen U) :
    Function.Surjective ((hilbertLabelledTautologicalTensorAlgebraQuotient S k).right.hom.app (op U)) :=
  directImageStructureAlgebraMap_surjective (q).left (P).hom (Over.w (q)) U hU

end QtSelection.Geometry.Character
