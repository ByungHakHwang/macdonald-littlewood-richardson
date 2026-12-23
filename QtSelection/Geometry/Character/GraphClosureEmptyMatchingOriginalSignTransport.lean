import QtSelection.Geometry.Character.GraphClosureEmptyMatchingOriginalSections
import QtSelection.Geometry.Character.GraphClosureEmptyOriginalAmbientSignTensorIso
import QtSelection.Geometry.Character.InverseAmbientPushforwardIsoRestrict

/-!
# The original matching sign sheaf under the Hilbert normalization
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open QtSelection.Geometry.Canonical

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

universe u v

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section SignTransport

set_option hygiene false
local notation "F" => Scheme.Modules.pushforward g
set_option hygiene true

variable {X Y : Scheme.{u}} (g : X ⟶ Y) {G : Type v} [Finite G]
  {M : X.Modules} {N : Y.Modules} (ρ : G → End M) (σ : G → End N) (χ : G → ℤ)

private def signPushforwardProductIso (e : (F).obj M ≅ N) :
    (F).obj (∏ᶜ fun _ : G ↦ M) ≅ ∏ᶜ fun _ : G ↦ N :=
  PreservesProduct.iso (F) (fun _ : G ↦ M) ≪≫ Pi.mapIso (fun _ : G ↦ e)

private theorem signPushforwardRelation (e : (F).obj M ≅ N)
    (he : ∀ a, (F).map (ρ a).asHom ≫ e.hom = e.hom ≫ (σ a).asHom) :
    (F).map (schemeModuleSignRelation ρ χ) ≫ (signPushforwardProductIso g e (G := G)).hom =
      e.hom ≫ schemeModuleSignRelation σ χ := by
  apply Pi.hom_ext
  intro a
  simp only [signPushforwardProductIso, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π,
    PreservesProduct.iso_hom, piComparison_comp_π_assoc, ← Functor.map_comp_assoc,
    schemeModuleSignRelation_π, Functor.map_sub, Functor.map_zsmul,
    Preadditive.sub_comp, Preadditive.zsmul_comp, Preadditive.comp_sub, Preadditive.comp_zsmul,
    Category.comp_id, he]
  rw [(F).map_id, Category.id_comp]

/-- A pushforward intertwining with the given label action preserves the native sign eigensheaf. -/
def signEigensheafPushforwardIso (e : (F).obj M ≅ N)
    (he : ∀ a, (F).map (ρ a).asHom ≫ e.hom = e.hom ≫ (σ a).asHom) :
    (F).obj (schemeModuleSignEigensheaf ρ χ) ≅ schemeModuleSignEigensheaf σ χ :=
  PreservesKernel.iso (F) (schemeModuleSignRelation ρ χ) ≪≫
    kernel.mapIso _ (schemeModuleSignRelation σ χ) e (signPushforwardProductIso g e (G := G))
      (signPushforwardRelation g ρ σ χ e he)

end SignTransport

section Matching

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)
  {W X : Scheme.{u}} (e : W ≅ emptyInputOrderedMatching K hn)
  (eX : X ≅ emptyInputGraphAmbient K hn) (p : W ⟶ X)
  (hp : p ≫ eX.hom = emptyInputMatchingToNormalizedAmbient K hn e)

private abbrev Permutations (_ : Type u) (n : ℕ) := Equiv.Perm (OrderedLabel.{u} n)

local notation "χ" => (fun a : Permutations K n ↦ (Equiv.Perm.sign a : ℤ))
local notation "q" => emptyInputMatchingToNormalizedAmbient K hn e
local notation "ρ" => emptyInputMatchingModuleActionViaIso K hn e
local notation "σ" => emptyInputMatchingOriginalModuleAction K hn e eX p hp
local notation "F" => Scheme.Modules.pushforward eX.inv

include hp in
private theorem normalizedMatching_comp_ambient_inv : (q) ≫ eX.inv = p := by
  rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def matchingOriginalDirectImageIso :
    (F).obj (emptyInputMatchingModuleViaIso K hn e) ≅ schemeClosedStructureModule p :=
  (Scheme.Modules.pushforwardComp (q) eX.inv ≪≫
    Scheme.Modules.pushforwardCongr (normalizedMatching_comp_ambient_inv K hn e eX p hp)).app
      (SheafOfModules.unit W.ringCatSheaf)

private theorem transportedAppLE_commutes {W : Scheme.{u}} (r : W ⟶ W) {U V : W.Opens}
    (e : V = U) (hU : U ≤ r ⁻¹ᵁ U) (hV : V ≤ r ⁻¹ᵁ V) (x : Γ(W, U)) :
    W.presheaf.map (eqToHom e).op (r.appLE U U hU x) =
      r.appLE V V hV (W.presheaf.map (eqToHom e).op x) := by
  subst e
  simp

private theorem matchingOriginalDirectImageIso_equivariant (a : Permutations K n) :
    (F).map ((ρ) a).asHom ≫ (matchingOriginalDirectImageIso K hn e eX p hp).hom =
      (matchingOriginalDirectImageIso K hn e eX p hp).hom ≫ ((σ) a).asHom := by
  apply Scheme.Modules.hom_ext (X := X)
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  simp only [matchingOriginalDirectImageIso, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    emptyInputMatchingModuleActionViaIso, emptyInputMatchingOriginalModuleAction, structurePushforwardMapOver_app]
  apply transportedAppLE_commutes

/-- Pushing the normalized sign sheaf along the inverse Hilbert normalization recovers the original sign sheaf. -/
def emptyInputMatchingOriginalSignPushforwardIso :
    (F).obj (emptyInputMatchingSignSheafViaIso K hn e) ≅ emptyInputMatchingOriginalSignSheaf K hn e eX p hp :=
  signEigensheafPushforwardIso eX.inv (ρ) (σ) χ (matchingOriginalDirectImageIso K hn e eX p hp)
    (matchingOriginalDirectImageIso_equivariant K hn e eX p hp)

/-- The sign sheaf on the original Hilbert triple is the restriction of the
normalized matching sign sheaf along the actual ambient isomorphism. -/
def emptyInputMatchingOriginalSignRestrictIso :
    (emptyInputMatchingSignSheafViaIso K hn e).restrict eX.hom ≅
      emptyInputMatchingOriginalSignSheaf K hn e eX p hp :=
  (inverseAmbientPushforwardIsoRestrict eX).symm.app _ ≪≫
    emptyInputMatchingOriginalSignPushforwardIso K hn e eX p hp

end Matching

section Graph

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
  [Flat (isospectralToHilbert K hn)]

local notation "In" => emptyInputOrderedInputSignSheaf K hn
local notation "eL" => emptyLeftOrderedNativeMatchingIso K hn
local notation "eR" => emptyRightOrderedNativeMatchingIso K hn
local notation "jL" => emptyLeftNativeGraphAmbientIso K hn
local notation "jR" => emptyRightNativeGraphAmbientIso K hn
local notation "gL" => (hilbertUnionGraphMap K 0 n).imageι
local notation "gR" => (hilbertUnionGraphMap K n 0).imageι
local notation "pL" => emptyLeftOrderedNativeMatchingToHilbertAmbient K hn
local notation "pR" => emptyRightOrderedNativeMatchingToHilbertAmbient K hn
local notation "hL" => emptyLeftOrderedNativeMatching_normalizedGraphAmbient K hn
local notation "hR" => emptyRightOrderedNativeMatching_normalizedGraphAmbient K hn
local notation "sL" => emptyInputMatchingOriginalSignRestrictIso K hn eL jL pL hL
local notation "sR" => emptyInputMatchingOriginalSignRestrictIso K hn eR jR pR hR

/-- The closed graph quotient on the left-empty triple is its literal matching sign eigensheaf. -/
theorem exists_emptyLeftOriginalAmbientLiteralGraphSignIso_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : schemeModuleTensor (schemeClosedStructureModule (gL)) ((In).restrict (jL).hom) ≅
        emptyInputMatchingOriginalSignSheaf K hn eL jL pL hL,
      schemeModuleClosedTensorQuotient (gL) ((In).restrict (jL).hom) ≫ a.hom =
        (Scheme.Modules.restrictFunctor (jL).hom).map (emptyInputMatchingSignRestrictionViaIso K hn eL) ≫ (sL).hom := by
  obtain ⟨e, he⟩ := exists_emptyLeftOriginalAmbientGraphSignIso_of_flat_of_socle K hn hSocle
  exact ⟨e ≪≫ (sL), by rw [Iso.trans_hom, ← Category.assoc, he]⟩

/-- The closed graph quotient on the right-empty triple is its literal matching sign eigensheaf. -/
theorem exists_emptyRightOriginalAmbientLiteralGraphSignIso_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : schemeModuleTensor (schemeClosedStructureModule (gR)) ((In).restrict (jR).hom) ≅
        emptyInputMatchingOriginalSignSheaf K hn eR jR pR hR,
      schemeModuleClosedTensorQuotient (gR) ((In).restrict (jR).hom) ≫ a.hom =
        (Scheme.Modules.restrictFunctor (jR).hom).map (emptyInputMatchingSignRestrictionViaIso K hn eR) ≫ (sR).hom := by
  obtain ⟨e, he⟩ := exists_emptyRightOriginalAmbientGraphSignIso_of_flat_of_socle K hn hSocle
  exact ⟨e ≪≫ (sR), by rw [Iso.trans_hom, ← Category.assoc, he]⟩

end Graph

end QtSelection.Geometry.Character
