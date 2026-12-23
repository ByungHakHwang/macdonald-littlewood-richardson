import QtSelection.Geometry.Character.GraphClosureEmptyInputSignTensorIso
import QtSelection.Geometry.Character.GraphClosureEmptyOrderedNormalization

/-!
# Sign restriction before removing an empty block

The actual ordered matching schemes for the left and right empty blocks have
isomorphic structure direct images over the surviving Hilbert pair. This
identification intertwines label permutations, and the resulting isomorphism
of sign sheaves respects restriction from the input.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u v

set_option backward.isDefEq.respectTransparency false

section StructureDirectImage

variable {X Y Z : Scheme.{u}} {p : Y ⟶ X} {q : Z ⟶ X}

private theorem structurePushforwardMapOver_id (p : Y ⟶ X) :
    structurePushforwardMapOver (𝟙 Y) (Category.id_comp p) = 𝟙 (schemeClosedStructureModule p) := by
  apply Scheme.Modules.hom_ext (X := X)
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  rw [structurePushforwardMapOver_app, Scheme.Modules.Hom.id_app]
  simp [Scheme.Hom.appLE]
  exact congrArg (fun f : Γ(Y, p ⁻¹ᵁ U) ⟶ Γ(Y, p ⁻¹ᵁ U) ↦ f x)
    (Y.presheaf.map_id (op (p ⁻¹ᵁ U)))

/-- An isomorphism of schemes over a fixed base identifies their structure direct images. -/
def structureDirectImageIsoOver (e : Z ≅ Y) (h : e.hom ≫ p = q) :
    schemeClosedStructureModule p ≅ schemeClosedStructureModule q where
  hom := structurePushforwardMapOver e.hom h
  inv := structurePushforwardMapOver e.inv (by rw [← h, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← structurePushforwardMapOver_comp, ← structurePushforwardMapOver_id p]
    exact structurePushforwardMapOver_congr e.inv_hom_id _ _
  inv_hom_id := by
    rw [← structurePushforwardMapOver_comp, ← structurePushforwardMapOver_id q]
    exact structurePushforwardMapOver_congr e.hom_inv_id _ _

@[simp]
theorem structureDirectImageIsoOver_hom (e : Z ≅ Y) (h : e.hom ≫ p = q) :
    (structureDirectImageIsoOver e h).hom = structurePushforwardMapOver e.hom h := rfl

end StructureDirectImage

section SignIso

variable {X : Scheme.{u}} {G : Type v} {M N : X.Modules}
  (ρ : G → End M) (τ : G → End N) (χ : G → ℤ)
  (e : M ≅ N) (h : ∀ σ, (ρ σ).asHom ≫ e.hom = e.hom ≫ (τ σ).asHom)

include h in
private theorem inverse_intertwines (σ : G) : (τ σ).asHom ≫ e.inv = e.inv ≫ (ρ σ).asHom := by
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h σ, Iso.inv_hom_id_assoc]

variable [Finite G]

private def signIsoOfIntertwiner : schemeModuleSignEigensheaf ρ χ ≅ schemeModuleSignEigensheaf τ χ where
  hom := schemeModuleSignEigensheafMap ρ τ χ e.hom h
  inv := schemeModuleSignEigensheafMap τ ρ χ e.inv (inverse_intertwines ρ τ e h)
  hom_inv_id := by
    apply (cancel_mono (schemeModuleSignEigensheafι ρ χ)).mp
    simp [Category.assoc]
  inv_hom_id := by
    apply (cancel_mono (schemeModuleSignEigensheafι τ χ)).mp
    simp [Category.assoc]

end SignIso

section Matching

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

private abbrev SignTransportPerm (_ : Type u) (n : ℕ) := Equiv.Perm (OrderedLabel.{u} n)

local notation "X" => emptyInputGraphAmbient S hn
local notation "Y" => emptyInputOrderedInputs S hn
local notation "Z" => emptyInputOrderedMatching S hn
local notation "p" => emptyInputOrderedInputsToAmbient S hn
local notation "q" => emptyInputOrderedMatchingToAmbient S hn
local notation "j" => emptyInputOrderedMatchingToInputs S hn
local notation "o" => isospectralToOrderedPoints S hn
local notation "χ" => (fun σ : SignTransportPerm S n ↦ (Equiv.Perm.sign σ : ℤ))

variable {W : Scheme.{u}} (e : W ≅ emptyInputOrderedMatching S hn)

/-- The literal ordered matching projected to the Hilbert pair with the empty
Hilbert factor removed. -/
abbrev emptyInputMatchingToNormalizedAmbient : W ⟶ X := e.hom ≫ (q)

/-- Keep the surviving ordered input and forget the ordering of the output. -/
abbrev emptyInputMatchingToNormalizedInputs : W ⟶ Y := e.hom ≫ (j)

@[reassoc]
theorem emptyInputMatchingToNormalizedInputs_toAmbient :
    emptyInputMatchingToNormalizedInputs S hn e ≫ (p) =
      emptyInputMatchingToNormalizedAmbient S hn e :=
  Category.assoc _ _ _

/-- Simultaneous relabelling of the surviving input and output of the literal
matching. -/
def emptyInputMatchingRelabelViaIso (σ : Equiv.Perm (OrderedLabel.{u} n)) : W ⟶ W :=
  e.hom ≫ emptyInputOrderedMatchingRelabel S hn σ ≫ e.inv

@[reassoc]
theorem emptyInputMatchingRelabelViaIso_hom (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    emptyInputMatchingRelabelViaIso S hn e σ ≫ e.hom =
      e.hom ≫ emptyInputOrderedMatchingRelabel S hn σ := by
  simp [emptyInputMatchingRelabelViaIso, Category.assoc]

@[reassoc]
theorem emptyInputMatchingRelabelViaIso_fst (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    emptyInputMatchingRelabelViaIso S hn e σ ≫ e.hom ≫ pullback.fst (o) (o) =
      e.hom ≫ pullback.fst (o) (o) ≫ (isospectralRelabelIso S hn σ).hom := by
  rw [← Category.assoc, emptyInputMatchingRelabelViaIso_hom, Category.assoc,
    emptyInputOrderedMatchingRelabel_fst]

@[reassoc]
theorem emptyInputMatchingRelabelViaIso_snd (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    emptyInputMatchingRelabelViaIso S hn e σ ≫ e.hom ≫ pullback.snd (o) (o) =
      e.hom ≫ pullback.snd (o) (o) ≫ (isospectralRelabelIso S hn σ).hom := by
  rw [← Category.assoc, emptyInputMatchingRelabelViaIso_hom, Category.assoc,
    emptyInputOrderedMatchingRelabel_snd]

@[reassoc]
theorem emptyInputMatchingRelabelViaIso_toInputs (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    emptyInputMatchingRelabelViaIso S hn e σ ≫ emptyInputMatchingToNormalizedInputs S hn e =
      emptyInputMatchingToNormalizedInputs S hn e ≫ emptyInputOrderedInputsRelabel S hn σ := by
  simp only [emptyInputMatchingToNormalizedInputs, Category.assoc, emptyInputMatchingRelabelViaIso_hom_assoc,
    emptyInputOrderedMatchingRelabel_toInputs]

@[reassoc]
theorem emptyInputMatchingRelabelViaIso_toAmbient (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    emptyInputMatchingRelabelViaIso S hn e σ ≫ emptyInputMatchingToNormalizedAmbient S hn e =
      emptyInputMatchingToNormalizedAmbient S hn e := by
  simp only [emptyInputMatchingToNormalizedAmbient, emptyInputMatchingRelabelViaIso_hom_assoc,
    emptyInputOrderedMatchingRelabel_toAmbient]

/-- Structure direct image of the literal ordered matching over the normalized ambient. -/
abbrev emptyInputMatchingModuleViaIso : (X).Modules :=
  schemeClosedStructureModule (emptyInputMatchingToNormalizedAmbient S hn e)

/-- The relabelling acts by pullback on the actual structure direct image. -/
def emptyInputMatchingModuleActionViaIso (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    End (emptyInputMatchingModuleViaIso S hn e) :=
  End.of (structurePushforwardMapOver (emptyInputMatchingRelabelViaIso S hn e σ)
    (emptyInputMatchingRelabelViaIso_toAmbient S hn e σ))

/-- The sign subsheaf of the actual structure direct image. -/
abbrev emptyInputMatchingSignSheafViaIso : (X).Modules :=
  schemeModuleSignEigensheaf (emptyInputMatchingModuleActionViaIso S hn e) χ

private def emptyInputMatchingRestrictionViaIso :
    emptyInputOrderedInputModule S hn ⟶ emptyInputMatchingModuleViaIso S hn e :=
  structurePushforwardMapOver (emptyInputMatchingToNormalizedInputs S hn e)
    (emptyInputMatchingToNormalizedInputs_toAmbient S hn e)

private theorem emptyInputMatchingRestrictionViaIso_equivariant (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (emptyInputOrderedInputModuleAction S hn σ).asHom ≫ emptyInputMatchingRestrictionViaIso S hn e =
      emptyInputMatchingRestrictionViaIso S hn e ≫ (emptyInputMatchingModuleActionViaIso S hn e σ).asHom := by
  dsimp only [emptyInputOrderedInputModuleAction, emptyInputMatchingModuleActionViaIso,
    emptyInputMatchingRestrictionViaIso]
  rw [← structurePushforwardMapOver_comp, ← structurePushforwardMapOver_comp]
  exact structurePushforwardMapOver_congr (emptyInputMatchingRelabelViaIso_toInputs S hn e σ).symm _ _

/-- Restrict signed input functions to the literal ordered matching. -/
def emptyInputMatchingSignRestrictionViaIso :
    emptyInputOrderedInputSignSheaf S hn ⟶ emptyInputMatchingSignSheafViaIso S hn e :=
  schemeModuleSignEigensheafMap (emptyInputOrderedInputModuleAction S hn)
    (emptyInputMatchingModuleActionViaIso S hn e) χ (emptyInputMatchingRestrictionViaIso S hn e)
    (emptyInputMatchingRestrictionViaIso_equivariant S hn e)

private def emptyInputMatchingDirectImageIso :
    emptyInputOrderedMatchingModule S hn ≅ emptyInputMatchingModuleViaIso S hn e :=
  structureDirectImageIsoOver e rfl

private theorem emptyInputMatchingDirectImageIso_equivariant (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (emptyInputOrderedMatchingModuleAction S hn σ).asHom ≫ (emptyInputMatchingDirectImageIso S hn e).hom =
      (emptyInputMatchingDirectImageIso S hn e).hom ≫ (emptyInputMatchingModuleActionViaIso S hn e σ).asHom := by
  dsimp only [emptyInputOrderedMatchingModuleAction, emptyInputMatchingModuleActionViaIso,
    emptyInputMatchingDirectImageIso, structureDirectImageIsoOver]
  rw [← structurePushforwardMapOver_comp, ← structurePushforwardMapOver_comp]
  exact structurePushforwardMapOver_congr (emptyInputMatchingRelabelViaIso_hom S hn e σ).symm _ _

/-- Identification of the signed direct images intertwining the simultaneous label action. -/
def emptyInputMatchingSignIsoViaIso :
    emptyInputOrderedMatchingSignSheaf S hn ≅ emptyInputMatchingSignSheafViaIso S hn e :=
  signIsoOfIntertwiner (emptyInputOrderedMatchingModuleAction S hn) (emptyInputMatchingModuleActionViaIso S hn e)
    χ (emptyInputMatchingDirectImageIso S hn e) (emptyInputMatchingDirectImageIso_equivariant S hn e)

private theorem emptyInputMatchingDirectImageIso_restriction :
    emptyInputOrderedModuleRestriction S hn ≫ (emptyInputMatchingDirectImageIso S hn e).hom =
      emptyInputMatchingRestrictionViaIso S hn e := by
  dsimp only [emptyInputOrderedModuleRestriction, emptyInputMatchingDirectImageIso, structureDirectImageIsoOver,
    emptyInputMatchingRestrictionViaIso]
  rw [← structurePushforwardMapOver_comp]

/-- The signed restriction commutes with changing the matching by the normalization isomorphism. -/
theorem emptyInputMatchingSignIsoViaIso_restriction :
    emptyInputOrderedSignRestriction S hn ≫ (emptyInputMatchingSignIsoViaIso S hn e).hom =
      emptyInputMatchingSignRestrictionViaIso S hn e := by
  apply (cancel_mono (schemeModuleSignEigensheafι (emptyInputMatchingModuleActionViaIso S hn e) χ)).mp
  simp only [emptyInputMatchingSignIsoViaIso, signIsoOfIntertwiner, emptyInputMatchingSignRestrictionViaIso,
    Category.assoc, schemeModuleSignEigensheafMap_ι, emptyInputOrderedSignRestriction_ι_assoc,
    emptyInputMatchingDirectImageIso_restriction]

end Matching

section Graph

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)

local notation "In" => emptyInputOrderedInputSignSheaf K hn
local notation "Δ" => emptyInputGraphDiagonal K hn
local notation "Target" => schemeModuleTensor (schemeClosedStructureModule (Δ)) (In)
local notation "quotient" => schemeModuleClosedTensorQuotient (Δ) (In)

variable [IsAlgClosed K] [flat : Flat (isospectralToHilbert K hn)]

include flat

set_option maxHeartbeats 800000 in
private theorem exists_emptyInputMatchingSignSheafViaIso_of_flat_of_socle {W : Scheme.{u}}
    (e : W ≅ emptyInputOrderedMatching K hn) (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : Target ≅ emptyInputMatchingSignSheafViaIso K hn e,
      quotient ≫ a.hom = emptyInputMatchingSignRestrictionViaIso K hn e := by
  obtain ⟨a, ha⟩ := exists_emptyInputOrderedMatchingSignSheafIso_of_flat_of_socle K hn hSocle
  refine ⟨a ≪≫ emptyInputMatchingSignIsoViaIso K hn e, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, ha, emptyInputMatchingSignIsoViaIso_restriction]

/-- The actual ordered matching with an empty left input, pushed to the
surviving Hilbert pair, has the canonical diagonal sign quotient. -/
theorem exists_emptyLeftMatchingSignSheafIso_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : Target ≅ emptyInputMatchingSignSheafViaIso K hn (emptyLeftOrderedNativeMatchingIso K hn),
      quotient ≫ a.hom = emptyInputMatchingSignRestrictionViaIso K hn (emptyLeftOrderedNativeMatchingIso K hn) :=
  exists_emptyInputMatchingSignSheafViaIso_of_flat_of_socle K hn (emptyLeftOrderedNativeMatchingIso K hn) hSocle

/-- The actual ordered matching with an empty right input, pushed to the
surviving Hilbert pair, has the canonical diagonal sign quotient. -/
theorem exists_emptyRightMatchingSignSheafIso_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : Target ≅ emptyInputMatchingSignSheafViaIso K hn (emptyRightOrderedNativeMatchingIso K hn),
      quotient ≫ a.hom = emptyInputMatchingSignRestrictionViaIso K hn (emptyRightOrderedNativeMatchingIso K hn) :=
  exists_emptyInputMatchingSignSheafViaIso_of_flat_of_socle K hn (emptyRightOrderedNativeMatchingIso K hn) hSocle

end Graph

end QtSelection.Geometry.Character
