import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualGluing

/-!
# Quasicoherence of the two coefficient modules on the compatible opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Representable

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

set_option hygiene false
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

section Chart

variable (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

local notation "B" => CommRingCat.of (CoordinateRing K (ferrersWords E))
local notation "R" => CommRingCat.of (nestedChartRing K D E)
local notation "A" => CommRingCat.of (nestedOrderedChartTensorRing K D E)
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "γ" => CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom
local notation "α" => CommRingCat.ofHom (algebraMap R A)
local notation "DLine" => largerFerrersDeterminantDualSheaf K k E

private theorem orderedLargerDeterminantOnChart_isQuasicoherent
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
    (hs : ∀ t, ferrersWords E (ix (some t)) = ferrersWords D t)
    (hSocle : ∀ r ≤ k + 1, punctualOrderedFiberSocleOneAt K r) :
    ((G).restrict j).IsQuasicoherent := by
  let b := Spec.map (α)
  let τ := b ≫ Spec.map (γ)
  have hτ : τ = Spec.map (γ ≫ α) := (Spec.map_comp _ _).symm
  let : (DLine).IsQuasicoherent := by
    unfold largerFerrersDeterminantDualSheaf
    infer_instance
  let V := (moduleSpecΓFunctor («R» := B)).obj (DLine)
  let eV : (DLine) ≅ tilde V := (asIso (DLine).fromTildeΓ).symm
  let W := (ModuleCat.extendScalars (γ ≫ α).hom).obj V
  let ePull : (Scheme.Modules.pullback τ).obj (DLine) ≅ tilde W :=
    (Scheme.Modules.pullbackCongr hτ).app (DLine) ≪≫
      (Scheme.Modules.pullback (Spec.map (γ ≫ α))).mapIso eV ≪≫
      tildePullbackAffineIso (γ ≫ α) V
  let e₁ := orderedNestedCanonicalDualRestrictIso K k D E hDE ix hs hSocle
  let e₂ := orderedNestedCanonicalDualGlobalDeterminantRestrictIso K k D E hDE ix hs hSocle
  let e : (G).restrict j ≅ tilde ((ModuleCat.restrictScalars (α).hom).obj W) :=
    e₂.symm ≪≫ e₁ ≪≫ (Scheme.Modules.pushforward b).mapIso ePull ≪≫ tildePushforwardAffineIso (α) W
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e.symm inferInstance

end Chart

private abbrev dualOpenIndex (_K : Type u) (k : ℕ) := CompatibleNestedFerrersPair.{u} (k + 1)

variable (hSocle : ∀ r ≤ k + 1, punctualOrderedFiberSocleOneAt K r) (i : dualOpenIndex K k)

local notation "U" => orderedCanonicalDualChartOpen K k

include hSocle in
/-- On each compatible image open the actual larger determinant direct
image is quasicoherent. -/
theorem orderedNestedLargerDeterminantDirectImage_chartOpen_isQuasicoherent :
    ((G).restrict ((U) i).ι).IsQuasicoherent := by
  let j := nestedChartToGlobal K i.val.1 i.val.2 (Nat.succ_pos k) (Nat.succ_pos (k + 1))
  let p := j.isoOpensRange.inv
  have hp : p ≫ j = ((U) i).ι := j.isoOpensRange_inv_comp
  let ix := exists_ferrersWords_optionEquiv i.val.1 i.val.2 i.property
  let : ((G).restrict j).IsQuasicoherent :=
    orderedLargerDeterminantOnChart_isQuasicoherent K k i.val.1 i.val.2 i.property ix.choose ix.choose_spec.1 hSocle
  let e : (G).restrict ((U) i).ι ≅ ((G).restrict j).restrict p :=
    (Scheme.Modules.restrictFunctorCongr hp).symm.app G ≪≫ (Scheme.Modules.restrictFunctorComp p j).app G
  exact (SheafOfModules.isQuasicoherent ((U) i).toScheme.ringCatSheaf).prop_of_iso e.symm inferInstance

include hSocle in
/-- The twisted dual is quasicoherent on the same actual image open. -/
theorem orderedNestedTwistedDualSheaf_chartOpen_isQuasicoherent :
    ((M).restrict ((U) i).ι).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent ((U) i).toScheme.ringCatSheaf).prop_of_iso
    (orderedCanonicalDualChartOpenIso K k hSocle i).symm
    (orderedNestedLargerDeterminantDirectImage_chartOpen_isQuasicoherent K k hSocle i)

end QtSelection.Geometry.MonomialChart.Atlas
