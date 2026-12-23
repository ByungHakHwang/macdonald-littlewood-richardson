import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualRestriction
import QtSelection.Geometry.MonomialChart.Atlas.TautologicalDeterminantClassifiedChart

/-!
# The two actual coefficient sheaves on the ordinary nested incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart Representable

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "H" => hilbertScheme K ((k + 1) + 1)
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "L" => hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
local notation "C" => CoordinateRing K (ferrersWords E)
local notation "i" => ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "b" => Spec.algebraMap R A
local notation "β" => Spec.map (CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

/-- The internal dual of the ordered finite direct image, twisted by
the ordinary nested canonical sheaf. -/
def orderedNestedTwistedDualSheaf : (N).Modules :=
  schemeModuleTensor
    (schemeModuleInternalHom ((Scheme.Modules.pushforward a).obj (O[Z])) (O[N])) ω

/-- The direct image of the pulled-back global larger determinant line. -/
def orderedNestedLargerDeterminantDirectImage : (N).Modules :=
  (Scheme.Modules.pushforward a).obj ((Scheme.Modules.pullback g).obj L)

variable (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

omit [Algebra ℚ K] in
/-- The larger Ferrers inclusion has its specified scalar structure. -/
theorem largerFerrersChart_over_base :
    i ≫ hilbertToBase K ((k + 1) + 1) = Spec.algebraMap K C :=
  chartInGlued_comp_gluedToBase K ferrersWords (ferrersWords_hasOne (Nat.succ_pos (k + 1))) E

omit [Algebra ℚ K] in
/-- The larger Ferrers inclusion classifies its universal coordinate family. -/
theorem largerFerrersUniversalFamily_classified :
    familyOfAffineHilbertPoint K ((k + 1) + 1) (i ≫ 𝟙 H) = largerFerrersUniversalFamily K k E := by
  apply familyOfAffineHilbertPoint_eq_of_classifying
  change familyToFerrers (Nat.succ_pos (k + 1)) (chartAffineFamily (AlgHom.id K C) (by simp)) = i ≫ 𝟙 H
  rw [Category.comp_id, chartAffineFamily_toFerrers]
  rw [show CommRingCat.ofHom (AlgHom.id K C).toRingHom = 𝟙 (CommRingCat.of C) from rfl,
    Spec.map_id, Category.id_comp]

/-- The global larger tautological determinant on a Ferrers chart
identifies with the determinant of that chart's universal family. The type names the chart as
`Spec C`, as the affine lemmas do. -/
def largerFerrersGlobalDeterminantRestrictIso :
    ((L).restrict i : (Spec (CommRingCat.of C)).Modules) ≅ largerFerrersDeterminantDualSheaf K k E :=
  hilbertFamilyDeterminantDualSheafAffineIsoOfFamily K (hilbertToBase K ((k + 1) + 1)) (𝟙 H) i
    (largerFerrersChart_over_base K k E) (largerFerrersUniversalFamily K k E)
      (largerFerrersUniversalFamily_classified K k E)

variable [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- On every compatible Ferrers chart, the actual twisted dual agrees
with the restriction of the direct image of the global larger determinant. -/
def orderedNestedCanonicalDualGlobalDeterminantRestrictIso
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
    (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)
    (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m) :
    (orderedNestedTwistedDualSheaf K k).restrict j ≅
      (orderedNestedLargerDeterminantDirectImage K k).restrict j := by
  let G := (Scheme.Modules.pullback g).obj L
  let τ := b ≫ β
  have hcomp : c ≫ g = τ ≫ i := by
    rw [Category.assoc]
    exact orderedNestedTensorChartInclusion_comp_largeHilbert K k D E
  let eL : (Scheme.Modules.pullback i).obj L ≅ largerFerrersDeterminantDualSheaf K k E :=
    (Scheme.Modules.restrictFunctorIsoPullback i).symm.app L ≪≫
      largerFerrersGlobalDeterminantRestrictIso K k E
  let eG : G.restrict c ≅ (Scheme.Modules.pullback τ).obj (largerFerrersDeterminantDualSheaf K k E) :=
    (Scheme.Modules.restrictFunctorIsoPullback c).app G ≪≫
      (Scheme.Modules.pullbackComp c g).app L ≪≫ (Scheme.Modules.pullbackCongr hcomp).app L ≪≫
      (Scheme.Modules.pullbackComp τ i).symm.app L ≪≫ (Scheme.Modules.pullback τ).mapIso eL
  let eR := orderedNestedTensorChartPushforwardRestrictIso K k D E G ≪≫
    (Scheme.Modules.pushforward b).mapIso eG
  exact orderedNestedCanonicalDualRestrictIso K k D E hDE ix hs hSocle ≪≫ eR.symm

end QtSelection.Geometry.MonomialChart.Atlas
