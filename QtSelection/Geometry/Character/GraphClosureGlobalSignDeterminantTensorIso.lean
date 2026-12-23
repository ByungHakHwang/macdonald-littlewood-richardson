import QtSelection.Geometry.Character.GraphClosureGlobalSignProduct

/-!
# The graph sign summand with its input determinant lines
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.Canonical

/-- The canonical restriction into the structure tensor is natural in the module. -/
theorem schemeModuleClosedTensorQuotient_naturality {X Y : Scheme.{u}} (j : Y ⟶ X)
    {L M : X.Modules} (f : L ⟶ M) :
    schemeModuleClosedTensorQuotient j L ≫ schemeModuleTensorMap (𝟙 (schemeClosedStructureModule j)) f =
      f ≫ schemeModuleClosedTensorQuotient j M := by
  ext U : 1
  apply ConcreteCategory.hom_ext
  intro x
  have hL := schemeModuleClosedTensorQuotient_app_smul j L U (1 : Γ(X, U)) x
  have hM := schemeModuleClosedTensorQuotient_app_smul j M U (1 : Γ(X, U)) (f.app U x)
  simp only [one_smul] at hL hM
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hL, hM]
  let z : Γ(schemeClosedStructureModule j, U) := j.app U (1 : Γ(X, U))
  have hTensor := schemeModuleTensorMap_app_tensorSection (𝟙 (schemeClosedStructureModule j)) f U z x
  simpa only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using hTensor

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas

set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (k l : ℕ)
  [flatFirst : Flat (isospectralToHilbert K (Nat.succ_pos k))]
  [flatSecond : Flat (isospectralToHilbert K (Nat.succ_pos l))]
  [flatOutput : Flat (isospectralToHilbert K (Nat.add_pos_left (Nat.succ_pos k) (l + 1)))]

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos l
local notation "hsum" => Nat.add_pos_left (Nat.succ_pos k) (l + 1)
local notation "closedGraph" => (globalUnionGraphMap K (hn) (hm) (hsum)).imageι
local notation "DeterminantLine" => graphOrderedInputExternalDeterminantLine K k l

include flatFirst flatSecond flatOutput in
/-- The matching sign direct image is the structure module of the actual graph
closure tensored with the two pulled-back tautological determinant lines.
The isomorphism identifies restriction along the graph with restriction of
ordered sign sections, using the determinant comparison on the source. -/
theorem exists_graphOrderedMatchingSignSheafDeterminantIso_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ e : schemeModuleTensor (schemeClosedStructureModule (closedGraph)) (DeterminantLine) ≅
        graphOrderedMatchingSignSheaf K (hn) (hm) (hsum),
      schemeModuleClosedTensorQuotient (closedGraph) (DeterminantLine) ≫ e.hom =
        (graphOrderedInputExternalDeterminantIso_of_flat_of_socle K k l hSocle).hom ≫
          graphOrderedSignRestriction K (hn) (hm) (hsum) := by
  let eDet := graphOrderedInputExternalDeterminantIso_of_flat_of_socle K k l hSocle
  obtain ⟨eSign, hSign⟩ := exists_graphOrderedMatchingSignSheafIso_of_flat_of_socle K (hn) (hm) (hsum) hSocle
  refine ⟨schemeModuleTensorCongrIso (Iso.refl _) eDet ≪≫ eSign, ?_⟩
  rw [Iso.trans_hom, schemeModuleTensorCongrIso_hom, Iso.refl_hom, ← Category.assoc,
    schemeModuleClosedTensorQuotient_naturality, Category.assoc, hSign]

end QtSelection.Geometry.Character
