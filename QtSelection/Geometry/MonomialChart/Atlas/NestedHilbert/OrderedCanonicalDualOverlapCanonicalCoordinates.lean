import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualSectionViaEqualPoint
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlapSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualCoordinateCongruence
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualAffineOverlap

/-!
# The canonical module in the common Ferrers overlap coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1900000

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "R" => nestedChartRing K D E
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "V" => ((j).opensRange ⊓ (j').opensRange : (N).Opens)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "f" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "g" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm
local notation "q₀" => Spec.algebraMap R T ≫ (j)
local notation "q₁" => Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ (j)
local notation "q₂" => Spec.map (CommRingCat.ofHom (g).toRingHom) ≫ (j')
local notation "qN" =>
  (Spec.map (CommRingCat.ofHom (f).toRingHom) ≫ (j) : Spec (CommRingCat.of T) ⟶ N)
local notation "h₀" => nestedChartOverlap_opensRange K D E D' E' hn hm
local notation "hQ₁" => nestedResidualRefinement_overBase K D E hn (f)
local notation "hfg" => @id ((q₁) = (q₂))
  (nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E')
local notation "hF" => (nestedChartOverlapCoeffHom_formallyEtale K D E D' E' hn hm).1
local notation "L" => nestedChartResidualModuleAt K T (q₁)
local notation "τ" => nestedChartOverlapSectionIso K (n := k + 1) hn D D' E E'

attribute [local instance] nestedChartOverlapAlgebra

local instance orderedCanonicalDualOverlapFirstSpecOpen :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (f).toRingHom)) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway («R» := CommRingCat.of R)
    (nestedChartOverlapDeterminant K D E D' E')

local instance orderedCanonicalDualOverlapSecondSpecOpen :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (g).toRingHom)) := by
  rw [nestedChartOverlapSecondCoeffHom_specMap]
  infer_instance

omit [Algebra ℚ K] in

theorem orderedCanonicalDualOverlapFirstPoint_eq : (q₀) = (q₁) := by
  have h : (f).toRingHom = algebraMap R T := rfl
  exact congrArg (fun u : R →+* T ↦ Spec.map (CommRingCat.ofHom u) ≫ (j)) h.symm

omit [Algebra ℚ K] in
/-- The first actual coefficient presentation gives the full affine intersection. -/
theorem orderedCanonicalDualOverlapFirstCanonical_opensRange : (qN).opensRange = V := by
  have hq := orderedCanonicalDualOverlapFirstPoint_eq K k D E D' E'
  have hRange : (qN).opensRange = (q₀).opensRange :=
    SetLike.coe_injective (congrArg (fun t : Spec (CommRingCat.of T) ⟶ (N) ↦ Set.range t) hq.symm)
  exact hRange.trans (h₀)

local notation "h₁" => orderedCanonicalDualOverlapFirstCanonical_opensRange K k D E D' E'

local instance orderedCanonicalDualOverlapLocalizationOpen : IsOpenImmersion (Spec.algebraMap R T) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway («R» := CommRingCat.of R)
    (nestedChartOverlapDeterminant K D E D' E')

omit [Algebra ℚ K] in
/-- The second affine presentation of the overlap has the same image. -/
theorem orderedCanonicalDualOverlapSecond_opensRange :
    (q₂).opensRange = (j).opensRange ⊓ (j').opensRange := by
  have hRange : (q₂).opensRange = (qN).opensRange :=
    SetLike.coe_injective (congrArg (fun t : Spec (CommRingCat.of T) ⟶ (N) ↦ Set.range t) (hfg).symm)
  exact hRange.trans (h₁)

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)

local notation "C₁" => chartAffineOpenCanonicalActualEquiv K D E hDE ix hs hn (f) (hF)

include hDE ix hs in
/-- Canonical sections on the intersection as duals of the actual first
embedded residual module, linear over the ambient section ring. -/
def orderedCanonicalDualOverlapCanonicalSectionIso :
    (ω).val.obj (op (V)) ≅
      (ModuleCat.restrictScalars (τ).hom.hom).obj (ModuleCat.of T (Dual T (L))) :=
  nestedCanonicalResidualSectionIsoViaEqualPoint K T (q₀) (q₁)
    (orderedCanonicalDualOverlapFirstPoint_eq K k D E D' E') (hQ₁) (C₁) (V) (h₀) (h₁)

/-- The first native coordinate is obtained by reading the canonical section
on the common affine spectrum. -/
theorem orderedCanonicalDualOverlapCanonicalSectionIso_hom_native (x : Γ(ω, V)) :
    (show Dual T (L) from (orderedCanonicalDualOverlapCanonicalSectionIso K k D E D' E' hDE ix hs).hom.hom x) =
    (nestedCanonicalResidualAffineSectionCoordinates K T (q₁) (hQ₁) (C₁)).hom
      ((ω).presheaf.map (eqToHom (h₁)).op x) := by
  delta orderedCanonicalDualOverlapCanonicalSectionIso nestedChartOverlapSectionIso
  have h := nestedCanonicalResidualSectionIsoViaEqualPoint_hom_apply K T (q₀) (q₁)
    (orderedCanonicalDualOverlapFirstPoint_eq K k D E D' E') (hQ₁) (C₁) (V) (h₀) (h₁) x
  with_reducible_and_instances exact h

end QtSelection.Geometry.MonomialChart.Atlas
