import QtSelection.Geometry.Canonical.SchemeModuleDualHomRestriction
import QtSelection.Geometry.Canonical.TensorOpenRestriction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalPushforward

/-!
# Restriction of the actual twisted dual to a compatible Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1200000

/-- Internal Hom is covariant in an isomorphism of its target. -/
def orderedCanonicalChartHomTargetIso {X : Scheme.{u}} (M : X.Modules) {N N' : X.Modules}
    (e : N ≅ N') :
    schemeModuleInternalHom M N ≅ schemeModuleInternalHom M N' :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
    ((PresheafOfModules.ihomFunctor (R := X.presheaf) M.val).mapIso
      ((SheafOfModules.forget X.ringCatSheaf).mapIso e))

set_option hygiene false
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "a" => orderedNestedFirstToNested K k
local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf
local notation "P" => (Scheme.Modules.pushforward a).obj (O[Z])
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => Spec (CommRingCat.of R)
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "b" => Spec.algebraMap R A
local notation "β" => Spec.map (CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- Restricting the internal dual of the actual finite direct image,
twisted by the ordinary nested canonical sheaf, gives the direct image
of the pulled-back larger Ferrers determinant line. -/
def orderedNestedCanonicalDualRestrictIso
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
    (hs : ∀ i : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some i)) = ferrersWords D i)
    (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m) :
    (schemeModuleTensor (schemeModuleInternalHom P (O[N])) ω).restrict j ≅
      (Scheme.Modules.pushforward b).obj
        ((Scheme.Modules.pullback (b ≫ β)).obj (largerFerrersDeterminantDualSheaf K k E)) := by
  let eT := schemeModuleTensorRestrictIso j (schemeModuleInternalHom P (O[N])) ω
  let eD := schemeModuleInternalHomRestrictIso j P (O[N])
  let eO := orderedCanonicalChartHomTargetIso ((P).restrict j) (Scheme.Modules.restrictUnitIso j)
  let eA := orderedNestedTensorChartCanonicalLargerFerrersPushforwardIso K k D E hDE ix hs hSocle
  exact eT ≪≫ schemeModuleTensorCongrIso («X» := X) (eD ≪≫ eO) (Iso.refl _) ≪≫ eA

end QtSelection.Geometry.MonomialChart.Atlas
