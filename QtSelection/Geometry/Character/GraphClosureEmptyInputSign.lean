import QtSelection.Geometry.Character.GraphClosureEmptyInputAmbient
import QtSelection.Geometry.Character.GraphClosureGlobalSign

/-!
# Native sign eigensheaves for a single surviving input
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

local notation "b" => ferrersToBase S hn
local notation "s" => isospectralToBase S hn
local notation "o" => isospectralToOrderedPoints S hn

variable (σ : Equiv.Perm (OrderedLabel.{u} n))

/-- Relabel the surviving ordered input without changing its unordered output. -/
def emptyInputOrderedInputsRelabel : emptyInputOrderedInputs S hn ⟶ emptyInputOrderedInputs S hn :=
  pullback.map (s) (b) (s) (b) (isospectralRelabelIso S hn σ).hom (𝟙 _) (𝟙 _)
    (by simp [isospectralToBase]) (by simp)

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputsRelabel_fst :
    emptyInputOrderedInputsRelabel S hn σ ≫ pullback.fst (s) (b) =
      pullback.fst (s) (b) ≫ (isospectralRelabelIso S hn σ).hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputsRelabel_snd :
    emptyInputOrderedInputsRelabel S hn σ ≫ pullback.snd (s) (b) = pullback.snd (s) (b) := by
  simp only [emptyInputOrderedInputsRelabel, pullback.map, pullback.lift_snd, Category.comp_id]

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputsRelabel_toAmbient :
    emptyInputOrderedInputsRelabel S hn σ ≫ emptyInputOrderedInputsToAmbient S hn =
      emptyInputOrderedInputsToAmbient S hn := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyInputOrderedInputsToAmbient_fst, emptyInputOrderedInputsRelabel_fst_assoc,
      isospectralRelabelIso_hom_toHilbert]
  · simp only [Category.assoc, emptyInputOrderedInputsToAmbient_snd, emptyInputOrderedInputsRelabel_snd]

/-- Relabel both ordered lists in the actual matching fibre product. -/
def emptyInputOrderedMatchingRelabel :
    emptyInputOrderedMatching S hn ⟶ emptyInputOrderedMatching S hn :=
  pullback.map (o) (o) (o) (o) (isospectralRelabelIso S hn σ).hom (isospectralRelabelIso S hn σ).hom
    (orderedPointRelabel S σ) (isospectralRelabelIso_hom_toOrderedPoints S hn σ).symm
    (isospectralRelabelIso_hom_toOrderedPoints S hn σ).symm

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingRelabel_fst :
    emptyInputOrderedMatchingRelabel S hn σ ≫ pullback.fst (o) (o) =
      pullback.fst (o) (o) ≫ (isospectralRelabelIso S hn σ).hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingRelabel_snd :
    emptyInputOrderedMatchingRelabel S hn σ ≫ pullback.snd (o) (o) =
      pullback.snd (o) (o) ≫ (isospectralRelabelIso S hn σ).hom :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem emptyInputOrderedMatchingRelabel_toInputs :
    emptyInputOrderedMatchingRelabel S hn σ ≫ emptyInputOrderedMatchingToInputs S hn =
      emptyInputOrderedMatchingToInputs S hn ≫ emptyInputOrderedInputsRelabel S hn σ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyInputOrderedMatchingToInputs_fst, emptyInputOrderedMatchingRelabel_fst,
      emptyInputOrderedInputsRelabel_fst, emptyInputOrderedMatchingToInputs_fst_assoc]
  · simp only [Category.assoc, emptyInputOrderedMatchingToInputs_snd, emptyInputOrderedMatchingRelabel_snd_assoc,
      isospectralRelabelIso_hom_toHilbert, emptyInputOrderedInputsRelabel_snd]

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingRelabel_toAmbient :
    emptyInputOrderedMatchingRelabel S hn σ ≫ emptyInputOrderedMatchingToAmbient S hn =
      emptyInputOrderedMatchingToAmbient S hn := by
  rw [emptyInputOrderedMatchingToAmbient, ← Category.assoc, emptyInputOrderedMatchingRelabel_toInputs,
    Category.assoc, emptyInputOrderedInputsRelabel_toAmbient]

local notation "X" => emptyInputGraphAmbient S hn
local notation "Y" => emptyInputOrderedInputs S hn
local notation "Z" => emptyInputOrderedMatching S hn
local notation "f" => emptyInputOrderedInputsToAmbient S hn
local notation "g" => emptyInputOrderedMatchingToAmbient S hn
local notation "j" => emptyInputOrderedMatchingToInputs S hn

/-- The structure direct image of the normalized ordered input. -/
abbrev emptyInputOrderedInputModule : (X).Modules :=
  (Scheme.Modules.pushforward (f)).obj (SheafOfModules.unit (Y).ringCatSheaf)

/-- The structure direct image of the actual self-matching scheme. -/
abbrev emptyInputOrderedMatchingModule : (X).Modules :=
  (Scheme.Modules.pushforward (g)).obj (SheafOfModules.unit (Z).ringCatSheaf)

/-- Restriction of functions to the actual matching scheme. -/
def emptyInputOrderedModuleRestriction : emptyInputOrderedInputModule S hn ⟶ emptyInputOrderedMatchingModule S hn :=
  structurePushforwardMapOver (j) rfl

/-- The action on input structure functions induced by relabelling. -/
def emptyInputOrderedInputModuleAction : End (emptyInputOrderedInputModule S hn) :=
  End.of (structurePushforwardMapOver (emptyInputOrderedInputsRelabel S hn σ)
    (emptyInputOrderedInputsRelabel_toAmbient S hn σ))

/-- The action on matching structure functions induced by relabelling. -/
def emptyInputOrderedMatchingModuleAction : End (emptyInputOrderedMatchingModule S hn) :=
  End.of (structurePushforwardMapOver (emptyInputOrderedMatchingRelabel S hn σ)
    (emptyInputOrderedMatchingRelabel_toAmbient S hn σ))

theorem emptyInputOrderedModuleRestriction_equivariant :
    (emptyInputOrderedInputModuleAction S hn σ).asHom ≫ emptyInputOrderedModuleRestriction S hn =
      emptyInputOrderedModuleRestriction S hn ≫ (emptyInputOrderedMatchingModuleAction S hn σ).asHom := by
  dsimp only [emptyInputOrderedInputModuleAction, emptyInputOrderedMatchingModuleAction,
    emptyInputOrderedModuleRestriction]
  rw [← structurePushforwardMapOver_comp, ← structurePushforwardMapOver_comp]
  congr 1
  exact (emptyInputOrderedMatchingRelabel_toInputs S hn σ).symm

private abbrev EmptyInputPerm (_ : Type u) (n : ℕ) := Equiv.Perm (OrderedLabel.{u} n)

local notation "χ" => (fun σ : EmptyInputPerm S n ↦ (Equiv.Perm.sign σ : ℤ))

/-- The actual sign eigensheaf of the surviving ordered input. -/
abbrev emptyInputOrderedInputSignSheaf : (X).Modules :=
  schemeModuleSignEigensheaf (emptyInputOrderedInputModuleAction S hn) χ

/-- The actual sign eigensheaf of the matching structure direct image. -/
abbrev emptyInputOrderedMatchingSignSheaf : (X).Modules :=
  schemeModuleSignEigensheaf (emptyInputOrderedMatchingModuleAction S hn) χ

/-- The canonical restriction of signed functions to the matching scheme. -/
def emptyInputOrderedSignRestriction : emptyInputOrderedInputSignSheaf S hn ⟶ emptyInputOrderedMatchingSignSheaf S hn :=
  schemeModuleSignEigensheafMap (emptyInputOrderedInputModuleAction S hn)
    (emptyInputOrderedMatchingModuleAction S hn) χ (emptyInputOrderedModuleRestriction S hn)
    (emptyInputOrderedModuleRestriction_equivariant S hn)

@[reassoc (attr := simp)]
theorem emptyInputOrderedSignRestriction_ι :
    emptyInputOrderedSignRestriction S hn ≫ schemeModuleSignEigensheafι (emptyInputOrderedMatchingModuleAction S hn) χ =
      schemeModuleSignEigensheafι (emptyInputOrderedInputModuleAction S hn) χ ≫ emptyInputOrderedModuleRestriction S hn :=
  schemeModuleSignEigensheafMap_ι _ _ _ _ _

end QtSelection.Geometry.Character
