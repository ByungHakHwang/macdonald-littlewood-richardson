import QtSelection.Geometry.Character.GraphClosureEmptyInputSignTransport

/-!
# The schematic graph image and sign quotient with one empty input

The ambient isomorphisms that remove the empty Hilbert factor identify the
schematic graph image inclusions with the diagonal. The sign quotient may
therefore be expressed using the actual graph image and the literal ordered
matching scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section TensorQuotient

variable {X Y Z : Scheme.{u}} {p : Y ⟶ X} {q : Z ⟶ X}

private theorem closedTensorQuotient_structureMapOver (f : Z ⟶ Y) (h : f ≫ p = q)
    (L : X.Modules) :
    schemeModuleClosedTensorQuotient p L ≫
        schemeModuleTensorMap (structurePushforwardMapOver f h) (𝟙 L) =
      schemeModuleClosedTensorQuotient q L := by
  apply Scheme.Modules.hom_ext (X := X)
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  have hp := schemeModuleClosedTensorQuotient_app_smul p L U (1 : Γ(X, U)) x
  have hq := schemeModuleClosedTensorQuotient_app_smul q L U (1 : Γ(X, U)) x
  simp only [one_smul, map_one] at hp hq
  have hf : (show Γ(Z, q ⁻¹ᵁ U) from
      (structurePushforwardMapOver f h).app U (1 : Γ(Y, p ⁻¹ᵁ U))) = 1 := by
    rw [structurePushforwardMapOver_app, map_one]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hp, hq,
    schemeModuleTensorMap_app_tensorSection, hf, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply]

private def closedTensorIsoOver (e : Z ≅ Y) (h : e.hom ≫ p = q) (L : X.Modules) :
    schemeModuleTensor (schemeClosedStructureModule p) L ≅
      schemeModuleTensor (schemeClosedStructureModule q) L :=
  schemeModuleTensorCongrIso (structureDirectImageIsoOver e h) (Iso.refl L)

private theorem closedTensorIsoOver_quotient (e : Z ≅ Y) (h : e.hom ≫ p = q) (L : X.Modules) :
    schemeModuleClosedTensorQuotient p L ≫ (closedTensorIsoOver e h L).hom =
      schemeModuleClosedTensorQuotient q L := by
  rw [closedTensorIsoOver, schemeModuleTensorCongrIso_hom, structureDirectImageIsoOver_hom,
    Iso.refl_hom]
  exact closedTensorQuotient_structureMapOver e.hom h L

end TensorQuotient

section GraphImage

variable (K : Type u) [Field K] {n : ℕ} (hn : 0 < n)

local notation "Δ" => emptyInputGraphDiagonal K hn
local notation "comparison" => emptyInputHilbertAmbientComparison K hn

private def normalizedHilbertIso : ferrersScheme K hn ≅ hilbertScheme K n :=
  eqToIso (by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ _ => rfl)

private theorem normalizedDiagonal_comparison :
    (Δ) ≫ (comparison).hom = (normalizedHilbertIso K hn).hom ≫ emptyInputUnionGraph K n := by
  let b := ferrersToBase K hn
  let t := hilbertToBase K n
  let e := normalizedHilbertIso K hn
  have hf : (comparison).hom ≫ pullback.fst t t = pullback.fst b b ≫ e.hom := by
    subst b t e
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ _ => exact pullback.lift_fst _ _ _
  have hs : (comparison).hom ≫ pullback.snd t t = pullback.snd b b ≫ e.hom := by
    subst b t e
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ _ => exact pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · calc
      ((Δ) ≫ (comparison).hom) ≫ pullback.fst t t =
          ((Δ) ≫ pullback.fst b b) ≫ e.hom := by
        rw [Category.assoc, Category.assoc, hf]
      _ = (e.hom ≫ emptyInputUnionGraph K n) ≫ pullback.fst t t := by
        rw [pullback.diagonal_fst b, Category.id_comp, Category.assoc, pullback.diagonal_fst t,
          Category.comp_id]
  · calc
      ((Δ) ≫ (comparison).hom) ≫ pullback.snd t t =
          ((Δ) ≫ pullback.snd b b) ≫ e.hom := by
        rw [Category.assoc, Category.assoc, hs]
      _ = (e.hom ≫ emptyInputUnionGraph K n) ≫ pullback.snd t t := by
        rw [pullback.diagonal_snd b, Category.id_comp, Category.assoc, pullback.diagonal_snd t,
          Category.comp_id]

/-- Remove the empty left Hilbert factor from the original ambient. -/
def emptyLeftNativeGraphAmbientIso :
    hilbertTriple K 0 n (0 + n) ≅ emptyInputGraphAmbient K hn :=
  emptyLeftHilbertAmbientIso K n ≪≫ (comparison).symm

/-- Remove the empty right Hilbert factor from the original ambient. -/
def emptyRightNativeGraphAmbientIso :
    hilbertTriple K n 0 n ≅ emptyInputGraphAmbient K hn :=
  emptyRightHilbertAmbientIso K n ≪≫ (comparison).symm

private def emptyLeftNormalizedGraphSourceIso :
    (hilbertUnionGraphMap K 0 n).image ≅ ferrersScheme K hn :=
  emptyLeftHilbertGraphClosureIso K n ≪≫ (normalizedHilbertIso K hn).symm

private def emptyRightNormalizedGraphSourceIso :
    (hilbertUnionGraphMap K n 0).image ≅ ferrersScheme K hn :=
  emptyRightHilbertGraphClosureIso K n ≪≫ (normalizedHilbertIso K hn).symm

theorem emptyLeftNormalizedGraphSourceIso_hom_diagonal :
    (emptyLeftNormalizedGraphSourceIso K hn).hom ≫ (Δ) =
      (hilbertUnionGraphMap K 0 n).imageι ≫ (emptyLeftNativeGraphAmbientIso K hn).hom := by
  apply (cancel_mono (comparison).hom).mp
  rw [Category.assoc, normalizedDiagonal_comparison]
  simp only [emptyLeftNormalizedGraphSourceIso, emptyLeftNativeGraphAmbientIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    emptyLeftHilbertGraphClosureIso_hom_diagonal]

theorem emptyRightNormalizedGraphSourceIso_hom_diagonal :
    (emptyRightNormalizedGraphSourceIso K hn).hom ≫ (Δ) =
      (hilbertUnionGraphMap K n 0).imageι ≫ (emptyRightNativeGraphAmbientIso K hn).hom := by
  apply (cancel_mono (comparison).hom).mp
  rw [Category.assoc, normalizedDiagonal_comparison]
  simp only [emptyRightNormalizedGraphSourceIso, emptyRightNativeGraphAmbientIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    emptyRightHilbertGraphClosureIso_hom_diagonal]

end GraphImage

section OrderedMatching

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)

local notation "In" => emptyInputOrderedInputSignSheaf K hn
local notation "leftGraph" => ((hilbertUnionGraphMap K 0 n).imageι ≫ (emptyLeftNativeGraphAmbientIso K hn).hom)
local notation "rightGraph" => ((hilbertUnionGraphMap K n 0).imageι ≫ (emptyRightNativeGraphAmbientIso K hn).hom)

private theorem nativeGraphTensorIso {Z : Scheme.{u}} (q : Z ⟶ emptyInputGraphAmbient K hn)
    (e : Z ≅ ferrersScheme K hn) (h : e.hom ≫ emptyInputGraphDiagonal K hn = q)
    {T : (emptyInputGraphAmbient K hn).Modules} (r : (In) ⟶ T)
    (a : schemeModuleTensor (schemeClosedStructureModule (emptyInputGraphDiagonal K hn)) (In) ≅ T)
    (ha : schemeModuleClosedTensorQuotient (emptyInputGraphDiagonal K hn) (In) ≫ a.hom = r) :
    ∃ b : schemeModuleTensor (schemeClosedStructureModule q) (In) ≅ T,
      schemeModuleClosedTensorQuotient q (In) ≫ b.hom = r := by
  let d := closedTensorIsoOver e h (In)
  refine ⟨d.symm ≪≫ a, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← closedTensorIsoOver_quotient e h (In), Category.assoc]
  change schemeModuleClosedTensorQuotient (emptyInputGraphDiagonal K hn) (In) ≫
    d.hom ≫ d.inv ≫ a.hom = r
  rw [Iso.hom_inv_id_assoc, ha]

variable [IsAlgClosed K] [Flat (isospectralToHilbert K hn)]

/-- With an empty left input, the native signed matching is the canonical
tensor quotient by the actual schematic union graph over the identified ambient. -/
theorem exists_emptyLeftNativeGraphMatchingSignSheafIso_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : schemeModuleTensor (schemeClosedStructureModule (leftGraph)) (In) ≅
        emptyInputMatchingSignSheafViaIso K hn (emptyLeftOrderedNativeMatchingIso K hn),
      schemeModuleClosedTensorQuotient (leftGraph) (In) ≫ a.hom =
        emptyInputMatchingSignRestrictionViaIso K hn (emptyLeftOrderedNativeMatchingIso K hn) := by
  obtain ⟨a, ha⟩ := exists_emptyLeftMatchingSignSheafIso_of_flat_of_socle K hn hSocle
  exact nativeGraphTensorIso K hn (leftGraph) (emptyLeftNormalizedGraphSourceIso K hn)
    (emptyLeftNormalizedGraphSourceIso_hom_diagonal K hn) _ a ha

/-- With an empty right input, the native signed matching is the canonical
tensor quotient by the actual schematic union graph over the identified ambient. -/
theorem exists_emptyRightNativeGraphMatchingSignSheafIso_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ a : schemeModuleTensor (schemeClosedStructureModule (rightGraph)) (In) ≅
        emptyInputMatchingSignSheafViaIso K hn (emptyRightOrderedNativeMatchingIso K hn),
      schemeModuleClosedTensorQuotient (rightGraph) (In) ≫ a.hom =
        emptyInputMatchingSignRestrictionViaIso K hn (emptyRightOrderedNativeMatchingIso K hn) := by
  obtain ⟨a, ha⟩ := exists_emptyRightMatchingSignSheafIso_of_flat_of_socle K hn hSocle
  exact nativeGraphTensorIso K hn (rightGraph) (emptyRightNormalizedGraphSourceIso K hn)
    (emptyRightNormalizedGraphSourceIso_hom_diagonal K hn) _ a ha

end OrderedMatching

end QtSelection.Geometry.Character
