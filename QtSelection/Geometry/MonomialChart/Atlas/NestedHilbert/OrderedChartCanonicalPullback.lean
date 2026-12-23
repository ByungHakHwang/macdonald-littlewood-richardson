import QtSelection.Geometry.Canonical.TildeAffinePullback
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartTensorIso

/-!
# Pullback of the nested canonical sheaf on an actual ordered chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "NestedChart" => nestedChartRing K D E
local notation "Ordered" => nestedOrderedChartTensorRing K D E
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "a" => orderedNestedFirstToNested K k
local notation "b" => Spec.algebraMap NestedChart Ordered
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The tensor-product spectrum maps to its chosen open in the real
ordered nested incidence. -/
def orderedNestedTensorChartInclusion : Spec (CommRingCat.of Ordered) ⟶ orderedNestedFirstScheme K k :=
  (orderedNestedCompatibleChartTensorIso K k D E).inv ≫ pullback.snd j a

instance orderedNestedTensorChartInclusion_isOpenImmersion :
    IsOpenImmersion (orderedNestedTensorChartInclusion K k D E) := by
  unfold orderedNestedTensorChartInclusion
  infer_instance

@[reassoc]
theorem orderedNestedTensorChartInclusion_comp_forget :
    orderedNestedTensorChartInclusion K k D E ≫ a = b ≫ j := by
  rw [orderedNestedTensorChartInclusion, Category.assoc, ← pullback.condition, ← Category.assoc,
    orderedNestedCompatibleChartTensorIso_inv_fst]

private abbrev chartIdentityPoint :=
  Spec.map (CommRingCat.ofHom (AlgHom.id K NestedChart).toRingHom) ≫ j

local notation "jPoint" => chartIdentityPoint K k D E
local notation "Ambient" => (jPoint) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Small" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (Ambient)
local notation "Large" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (Ambient)
local notation "Contained" => nestedHilbert_affinePoint_containment K (k + 1) (jPoint)
local notation "Residual" => AffineFamily.containmentKernel (Small) (Large) (Contained)
local notation "DualResidual" => Module.Dual NestedChart (Residual)
local notation "c" => orderedNestedTensorChartInclusion K k D E

set_option maxHeartbeats 2200000 in
/-- The pullback of the ordinary nested canonical sheaf on the actual
ordered chart is the scalar extension of the dual residual kernel. -/
def orderedNestedTensorChartCanonicalPullbackIso
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
    (hs : ∀ i : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some i)) = ferrersWords D i) :
    ((Scheme.Modules.pullback a).obj (ω)).restrict c ≅
      tilde (ModuleCat.of Ordered (Ordered ⊗[NestedChart] DualResidual)) := by
  let e := nestedCanonicalSheafChartIso K D E hDE ix hs hn
  let f := CommRingCat.ofHom (algebraMap NestedChart Ordered)
  exact (Scheme.Modules.restrictFunctorIsoPullback c).app _ ≪≫
    (Scheme.Modules.pullbackComp c a).app (ω) ≪≫
    (Scheme.Modules.pullbackCongr (orderedNestedTensorChartInclusion_comp_forget K k D E)).app (ω) ≪≫
    (Scheme.Modules.pullbackComp b j).symm.app (ω) ≪≫
    (Scheme.Modules.pullback b).mapIso (((Scheme.Modules.restrictFunctorIsoPullback j).app (ω)).symm ≪≫ e) ≪≫
    Canonical.tildePullbackAffineIso f (ModuleCat.of NestedChart DualResidual) ≪≫
    (tilde.functor (CommRingCat.of Ordered)).mapIso
      (Canonical.extendScalarsAlongAlgebraMapIso NestedChart Ordered (ModuleCat.of NestedChart DualResidual))

end QtSelection.Geometry.MonomialChart.Atlas
