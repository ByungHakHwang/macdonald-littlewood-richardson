import QtSelection.Geometry.Canonical.SchemeModuleSignEigensheaf
import QtSelection.Geometry.Canonical.StructurePushforwardBaseChangeTransitivity
import QtSelection.Geometry.Character.OrderedLabelAllocation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberBlockRelabel
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleDistinct

/-!
# Native global sign eigensheaves of the ordered matching diagram

The independent block permutations act on the ordered input and matching
structure direct images. Restriction of functions gives a canonical map
of the two native sign eigensheaves.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical
open QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry.Character

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {n m : ℕ}
  (σ : Equiv.Perm (OrderedLabel.{u} n)) (τ : Equiv.Perm (OrderedLabel.{u} m))

/-- The independent block permutations on all the consecutive labels. -/
def orderedConsecutiveBlockRelabel : Equiv.Perm (OrderedLabel.{u} (n + m)) :=
  (orderedLabelConsecutiveEquiv n m).permCongr (Equiv.Perm.sumCongr σ τ)

@[simp]
theorem orderedConsecutiveBlockRelabel_castAdd (i : OrderedLabel.{u} n) :
    orderedConsecutiveBlockRelabel σ τ ⟨Fin.castAdd m i.down⟩ = ⟨Fin.castAdd m (σ i).down⟩ := by
  change orderedConsecutiveBlockRelabel σ τ (orderedLabelConsecutiveEquiv n m (Sum.inl i)) =
    orderedLabelConsecutiveEquiv n m (Sum.inl (σ i))
  rw [orderedConsecutiveBlockRelabel, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem orderedConsecutiveBlockRelabel_natAdd (j : OrderedLabel.{u} m) :
    orderedConsecutiveBlockRelabel σ τ ⟨Fin.natAdd n j.down⟩ = ⟨Fin.natAdd n (τ j).down⟩ := by
  change orderedConsecutiveBlockRelabel σ τ (orderedLabelConsecutiveEquiv n m (Sum.inr j)) =
    orderedLabelConsecutiveEquiv n m (Sum.inr (τ j))
  rw [orderedConsecutiveBlockRelabel, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

variable (K : Type u) [Field K] [Algebra ℚ K]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "a" => isospectralToBase K hn
local notation "b" => isospectralToBase K hm
local notation "l" => isospectralPairAppend K hn hm
local notation "r" => isospectralToOrderedPoints K h

/-- Block relabelling on the actual ordered input pair over the coefficient base. -/
def isospectralPairBlockRelabel : isospectralPair K hn hm ⟶ isospectralPair K hn hm :=
  pullback.map (a) (b) (a) (b) (isospectralRelabelIso K hn σ).hom (isospectralRelabelIso K hm τ).hom
    (𝟙 _) (by simp [isospectralToBase]) (by simp [isospectralToBase])

@[reassoc]
theorem isospectralPairBlockRelabel_toHilbert :
    isospectralPairBlockRelabel σ τ K hn hm ≫ isospectralPairToHilbert K hn hm =
      isospectralPairToHilbert K hn hm := by
  apply pullback.hom_ext
  · simp only [Category.assoc, isospectralPairToHilbert_fst, isospectralPairBlockRelabel,
      pullback.map, pullback.lift_fst_assoc, isospectralRelabelIso_hom_toHilbert]
  · simp only [Category.assoc, isospectralPairToHilbert_snd, isospectralPairBlockRelabel,
      pullback.map, pullback.lift_snd_assoc, isospectralRelabelIso_hom_toHilbert]

@[reassoc]
theorem isospectralPairBlockRelabel_append :
    isospectralPairBlockRelabel σ τ K hn hm ≫ (l) =
      (l) ≫ orderedPointRelabel K (orderedConsecutiveBlockRelabel σ τ) := by
  apply (cancel_mono (orderedAppendIso K n m).inv).mp
  apply pullback.hom_ext
  · simp only [orderedAppendIso, Category.assoc, orderedBlockSplitMap_fst, isospectralPairAppend,
      orderedAppendMap_comp_orderedFirstBlockMap, isospectralPairToOrderedPoints_fst,
      orderedPointRelabel_comp_orderedFirstBlockMap K (orderedConsecutiveBlockRelabel σ τ) σ
        (orderedConsecutiveBlockRelabel_castAdd σ τ),
      orderedAppendMap_comp_orderedFirstBlockMap_assoc, isospectralPairToOrderedPoints_fst_assoc,
      isospectralPairBlockRelabel, pullback.map, pullback.lift_fst_assoc, isospectralRelabelIso_hom_toOrderedPoints]
  · simp only [orderedAppendIso, Category.assoc, orderedBlockSplitMap_snd, isospectralPairAppend,
      orderedAppendMap_comp_orderedSecondBlockMap, isospectralPairToOrderedPoints_snd,
      orderedPointRelabel_comp_orderedSecondBlockMap K (orderedConsecutiveBlockRelabel σ τ) τ
        (orderedConsecutiveBlockRelabel_natAdd σ τ),
      orderedAppendMap_comp_orderedSecondBlockMap_assoc, isospectralPairToOrderedPoints_snd_assoc,
      isospectralPairBlockRelabel, pullback.map, pullback.lift_snd_assoc, isospectralRelabelIso_hom_toOrderedPoints]

private def orderedMatchingRawBlockRelabel : pullback (l) (r) ⟶ pullback (l) (r) :=
  pullback.map (l) (r) (l) (r) (isospectralPairBlockRelabel σ τ K hn hm)
    (isospectralRelabelIso K h (orderedConsecutiveBlockRelabel σ τ)).hom
    (orderedPointRelabel K (orderedConsecutiveBlockRelabel σ τ))
    (isospectralPairBlockRelabel_append σ τ K hn hm).symm
    (isospectralRelabelIso_hom_toOrderedPoints K h (orderedConsecutiveBlockRelabel σ τ)).symm

/-- Simultaneous block relabelling on the native ordered union triple. -/
def orderedUnionTripleBlockRelabel : orderedUnionTriple K hn hm h ⟶ orderedUnionTriple K hn hm h :=
  (orderedUnionTripleIso K hn hm h).hom ≫ orderedMatchingRawBlockRelabel σ τ K hn hm h ≫
    (orderedUnionTripleIso K hn hm h).inv

@[reassoc]
theorem orderedUnionTripleBlockRelabel_toInput :
    orderedUnionTripleBlockRelabel σ τ K hn hm h ≫ orderedUnionTripleToInput K hn hm h =
      orderedUnionTripleToInput K hn hm h ≫ isospectralPairBlockRelabel σ τ K hn hm := by
  simp only [orderedUnionTripleToInput, orderedUnionTripleBlockRelabel, Category.assoc,
    Iso.inv_hom_id_assoc, orderedMatchingRawBlockRelabel, pullback.map, pullback.lift_fst]

@[reassoc]
theorem orderedUnionTripleBlockRelabel_toOutput :
    orderedUnionTripleBlockRelabel σ τ K hn hm h ≫ orderedUnionTripleToOutput K hn hm h =
      orderedUnionTripleToOutput K hn hm h ≫ (isospectralRelabelIso K h (orderedConsecutiveBlockRelabel σ τ)).hom := by
  simp only [orderedUnionTripleToOutput, orderedUnionTripleBlockRelabel, Category.assoc,
    Iso.inv_hom_id_assoc, orderedMatchingRawBlockRelabel, pullback.map, pullback.lift_snd]

@[reassoc]
theorem orderedUnionTripleBlockRelabel_toAmbient :
    orderedUnionTripleBlockRelabel σ τ K hn hm h ≫ orderedUnionTripleToAmbient K hn hm h =
      orderedUnionTripleToAmbient K hn hm h := by
  apply pullback.hom_ext
  · rw [Category.assoc, orderedUnionTripleToAmbient_fst K hn hm h,
      ← Category.assoc, orderedUnionTripleBlockRelabel_toInput, Category.assoc,
      isospectralPairBlockRelabel_toHilbert]
  · rw [Category.assoc, orderedUnionTripleToAmbient_snd K hn hm h,
      ← Category.assoc, orderedUnionTripleBlockRelabel_toOutput, Category.assoc,
      isospectralRelabelIso_hom_toHilbert]

section InputsOverAmbient

local notation "A" => unionGraphAmbient K hn hm h
local notation "inputProjection" => isospectralPairToHilbert K hn hm
local notation "v" => pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)

/-- The two ordered input schemes pulled back to the full Hilbert graph ambient. -/
abbrev orderedGraphInputsOverAmbient : Scheme.{u} := pullback (inputProjection) (v)

/-- Forget the ordered input labels over the full Hilbert graph ambient. -/
abbrev orderedGraphInputsToAmbient : orderedGraphInputsOverAmbient K hn hm h ⟶ A :=
  pullback.snd (inputProjection) (v)

/-- The native matching scheme maps to the pulled-back ordered input schemes. -/
def orderedUnionTripleToInputsOverAmbient : orderedUnionTriple K hn hm h ⟶ orderedGraphInputsOverAmbient K hn hm h :=
  pullback.lift (orderedUnionTripleToInput K hn hm h) (orderedUnionTripleToAmbient K hn hm h)
    (orderedUnionTripleToAmbient_fst K hn hm h).symm

/-- Relabel the pulled-back ordered input schemes independently in each block. -/
def orderedGraphInputsBlockRelabel : orderedGraphInputsOverAmbient K hn hm h ⟶ orderedGraphInputsOverAmbient K hn hm h :=
  pullback.map (inputProjection) (v) (inputProjection) (v) (isospectralPairBlockRelabel σ τ K hn hm) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, isospectralPairBlockRelabel_toHilbert]) (by simp)

@[reassoc (attr := simp)]
theorem orderedUnionTripleToInputsOverAmbient_toAmbient :
    orderedUnionTripleToInputsOverAmbient K hn hm h ≫ orderedGraphInputsToAmbient K hn hm h =
      orderedUnionTripleToAmbient K hn hm h :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem orderedGraphInputsBlockRelabel_toAmbient :
    orderedGraphInputsBlockRelabel σ τ K hn hm h ≫ orderedGraphInputsToAmbient K hn hm h =
      orderedGraphInputsToAmbient K hn hm h := by
  simp [orderedGraphInputsBlockRelabel, pullback.map]

/-- The map to the actual ordered inputs commutes with both label actions. -/
theorem orderedUnionTripleBlockRelabel_toInputsOverAmbient :
    orderedUnionTripleBlockRelabel σ τ K hn hm h ≫ orderedUnionTripleToInputsOverAmbient K hn hm h =
      orderedUnionTripleToInputsOverAmbient K hn hm h ≫ orderedGraphInputsBlockRelabel σ τ K hn hm h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedGraphInputsBlockRelabel, orderedUnionTripleToInputsOverAmbient,
      pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, orderedUnionTripleBlockRelabel_toInput]
  · rw [Category.assoc, orderedUnionTripleToInputsOverAmbient_toAmbient,
      orderedUnionTripleBlockRelabel_toAmbient, Category.assoc, orderedGraphInputsBlockRelabel_toAmbient,
      orderedUnionTripleToInputsOverAmbient_toAmbient]

end InputsOverAmbient

section StructurePushforward

open Scheme.Modules

variable {X Y Z V : Scheme.{u}} {p : Y ⟶ X} {q : Z ⟶ X} {s : V ⟶ X}

local notation "O[" X "]" => SheafOfModules.unit (X).ringCatSheaf
local notation "D[" f "," Y "]" => ((Scheme.Modules.pushforward (f)).obj (O[Y]))

/-- Pullback of functions on direct images along a map over a fixed base. -/
def structurePushforwardMapOver (f : Z ⟶ Y) (hf : f ≫ p = q) : D[p,Y] ⟶ D[q,Z] :=
  structurePushforwardBaseChangeAdjoint (j := 𝟙 X) (hf.trans (Category.comp_id q).symm) ≫
    (Scheme.Modules.pushforwardId X).hom.app (D[q,Z])

/-- On an open the direct image map applies the original map of functions. -/
theorem structurePushforwardMapOver_app (f : Z ⟶ Y) (hf : f ≫ p = q)
    (U : X.Opens) (x : Γ(Y, p ⁻¹ᵁ U)) :
    (structurePushforwardMapOver f hf).app U x =
      f.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ U) (by change q ⁻¹ᵁ U ≤ (f ≫ p) ⁻¹ᵁ U; rw [hf]) x := by
  unfold structurePushforwardMapOver
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, pushforwardId_hom_app_app]
  exact structurePushforwardBaseChangeAdjoint_app (j := 𝟙 X) (hf.trans (Category.comp_id q).symm) U x

/-- Equal maps over the base give equal pullbacks of functions. -/
theorem structurePushforwardMapOver_congr {f g : Z ⟶ Y} (e : f = g)
    (hf : f ≫ p = q) (hg : g ≫ p = q) :
    structurePushforwardMapOver f hf = structurePushforwardMapOver g hg := by
  subst g
  rfl

/-- Pullback of functions on direct images is contravariantly functorial. -/
theorem structurePushforwardMapOver_comp (f : Z ⟶ Y) (g : V ⟶ Z)
    (hf : f ≫ p = q) (hg : g ≫ q = s) :
    structurePushforwardMapOver (g ≫ f) (by rw [Category.assoc, hf, hg]) =
      structurePushforwardMapOver f hf ≫ structurePushforwardMapOver g hg := by
  ext U : 1
  apply ConcreteCategory.hom_ext
  intro x
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, structurePushforwardMapOver_app]
  exact (congrArg (fun k : Γ(Y, p ⁻¹ᵁ U) ⟶ Γ(V, s ⁻¹ᵁ U) ↦ k x)
    (Scheme.Hom.appLE_comp_appLE g f _ _ _ _ _)).symm

end StructurePushforward

section NativeActions

local notation "A" => unionGraphAmbient K hn hm h
local notation "Yin" => orderedGraphInputsOverAmbient K hn hm h
local notation "Ymatch" => orderedUnionTriple K hn hm h
local notation "forgetIn" => orderedGraphInputsToAmbient K hn hm h
local notation "forgetMatch" => orderedUnionTripleToAmbient K hn hm h

/-- The actual ordered input structure direct image over the entire ambient. -/
abbrev graphOrderedInputModule : (A).Modules :=
  (Scheme.Modules.pushforward (forgetIn)).obj (SheafOfModules.unit (Yin).ringCatSheaf)

/-- The actual matching structure direct image over the entire ambient. -/
abbrev graphOrderedMatchingModule : (A).Modules :=
  (Scheme.Modules.pushforward (forgetMatch)).obj (SheafOfModules.unit (Ymatch).ringCatSheaf)

/-- The canonical restriction from ordered inputs to the matching scheme. -/
def graphOrderedModuleRestriction : graphOrderedInputModule K hn hm h ⟶ graphOrderedMatchingModule K hn hm h :=
  structurePushforwardMapOver (orderedUnionTripleToInputsOverAmbient K hn hm h)
    (orderedUnionTripleToInputsOverAmbient_toAmbient K hn hm h)

/-- The native block relabelling on ordered input functions. -/
def graphOrderedInputModuleAction : End (graphOrderedInputModule K hn hm h) :=
  End.of (structurePushforwardMapOver (orderedGraphInputsBlockRelabel σ τ K hn hm h)
    (orderedGraphInputsBlockRelabel_toAmbient σ τ K hn hm h))

/-- The native block relabelling on matching functions. -/
def graphOrderedMatchingModuleAction : End (graphOrderedMatchingModule K hn hm h) :=
  End.of (structurePushforwardMapOver (orderedUnionTripleBlockRelabel σ τ K hn hm h)
    (orderedUnionTripleBlockRelabel_toAmbient σ τ K hn hm h))

/-- Restriction of the original ordered functions intertwines the two native label actions. -/
theorem graphOrderedModuleRestriction_equivariant :
    (graphOrderedInputModuleAction σ τ K hn hm h).asHom ≫ graphOrderedModuleRestriction K hn hm h =
      graphOrderedModuleRestriction K hn hm h ≫ (graphOrderedMatchingModuleAction σ τ K hn hm h).asHom := by
  dsimp only [graphOrderedInputModuleAction, graphOrderedModuleRestriction, graphOrderedMatchingModuleAction]
  rw [← structurePushforwardMapOver_comp, ← structurePushforwardMapOver_comp]
  congr 1
  exact (orderedUnionTripleBlockRelabel_toInputsOverAmbient σ τ K hn hm h).symm

private abbrev OrderedGraphBlockPerm (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)

local notation "BlockPerm" => OrderedGraphBlockPerm K n m
local notation "χ" => (fun g : BlockPerm ↦ (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ))
local notation "actIn" => (fun g : BlockPerm ↦ graphOrderedInputModuleAction g.1 g.2 K hn hm h)
local notation "actMatch" => (fun g : BlockPerm ↦ graphOrderedMatchingModuleAction g.1 g.2 K hn hm h)

/-- The sign eigensheaf of the ordered input algebra on the full ambient. -/
abbrev graphOrderedInputSignSheaf : (A).Modules :=
  schemeModuleSignEigensheaf actIn χ

/-- The sign eigensheaf of the matching structure direct image on the full ambient. -/
abbrev graphOrderedMatchingSignSheaf : (A).Modules :=
  schemeModuleSignEigensheaf actMatch χ

/-- Restriction of ordered functions gives the canonical sign sheaf morphism. -/
def graphOrderedSignRestriction : graphOrderedInputSignSheaf K hn hm h ⟶ graphOrderedMatchingSignSheaf K hn hm h :=
  schemeModuleSignEigensheafMap actIn actMatch χ (graphOrderedModuleRestriction K hn hm h)
    (fun g ↦ graphOrderedModuleRestriction_equivariant g.1 g.2 K hn hm h)

@[reassoc (attr := simp)]
theorem graphOrderedSignRestriction_ι :
    graphOrderedSignRestriction K hn hm h ≫ schemeModuleSignEigensheafι actMatch χ =
      schemeModuleSignEigensheafι actIn χ ≫ graphOrderedModuleRestriction K hn hm h :=
  schemeModuleSignEigensheafMap_ι actIn actMatch χ (graphOrderedModuleRestriction K hn hm h)
    (fun g ↦ graphOrderedModuleRestriction_equivariant g.1 g.2 K hn hm h)

end NativeActions

end QtSelection.Geometry.Character
