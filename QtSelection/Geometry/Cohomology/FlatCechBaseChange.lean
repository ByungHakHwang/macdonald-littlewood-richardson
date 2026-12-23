module

public import QtSelection.Geometry.Cohomology.AffineCechVanishing
public import QtSelection.Geometry.Cohomology.CechDerivedReverse
public import QtSelection.Geometry.Cohomology.CechIntersections
public import QtSelection.Geometry.Cohomology.FiniteCechFunctor
public import QtSelection.Geometry.Cohomology.StructureSectionBaseChange
public import QtSelection.Geometry.Cohomology.StructureUnitQuasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Structure cohomology after flat affine base change

The Čech complex of an affine cover with affine intersections computes
positive structure cohomology. Tensoring its finite products along a
flat base change preserves the homology.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.Basis Stacks.CategoryTheory.CechComplex
open TopologicalSpace
open scoped ChangeOfRings

namespace QtSelection.Geometry.Cohomology

universe u

/-- Positive structure cohomology that vanishes upstairs stays zero after
flat base change between affine base schemes. -/
theorem isZero_structureHgroup_succ_of_affine_flat_baseChange
    {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) [IsAffine S] [IsAffine T] [Flat f] [NoetherianSpace X]
    (W : OpenCover X) [Finite W.ι] (hW : W.carrier = ⊤)
    (hAffine : ∀ (k : ℕ) (y : Fin (k + 1) → W.ι), IsAffineOpen (inter W.obj y))
    (p : ℕ) (hV : ∀ q ≤ p, IsZero (Hgroup X.ringCatSheaf ⊤ (q + 1)
      (SheafOfModules.unit X.ringCatSheaf))) :
    IsZero (Hgroup Y.ringCatSheaf ⊤ (p + 1) (SheafOfModules.unit Y.ringCatSheaf)) := by
  let G := ModuleCat.extendScalars f.appTop.hom
  let : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat f.flat_appTop
  let : G.Additive := G.additive_of_preserves_binary_products
  let E_X := forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}
  let E_Y := forget₂ (ModuleCat Γ(T, ⊤)) AddCommGrpCat.{u}
  let PX := structureSectionsOver iX
  let PY := structureSectionsOver iY
  let C : OpenCover Y := {
    ι := W.ι
    carrier := ⊤
    obj := fun j ↦ g ⁻¹ᵁ W.obj j
    iSup_eq := by
      apply eq_top_iff.mpr
      intro y _
      have hy : g y ∈ W.carrier := by simp [hW]
      rw [← W.iSup_eq, Opens.mem_iSup] at hy
      exact Opens.mem_iSup.mpr hy
  }
  have hAffY (q : ℕ) (a : Fin (q + 1) → C.ι) : IsAffineOpen (inter C.obj a) := by
    let : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip (inferInstanceAs (IsAffineHom f))
    change IsAffineOpen (inter ((Opens.map g.base).obj ∘ W.obj) a)
    rw [inter_preimage_eq g.base W.obj a]
    exact (hAffine q a).preimage g
  let := structureUnit_isQuasicoherent X
  let := structureUnit_isQuasicoherent Y
  apply isZero_hgroup_succ_of_affineCover_cechVanishing (SheafOfModules.unit Y.ringCatSheaf) C p
  · intro j
    have h := hAffY 0 (fun _ ↦ j)
    rw [inter_eq_single] at h
    exact h
  · exact hAffY
  · intro q hq
    let n := q + 1
    have hX : IsZero (((cechComplexFunctor W.obj).obj
        (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf))).homology n) :=
      isZero_cechHomology_succ_of_affineCover_hgroupVanishing (SheafOfModules.unit X.ringCatSheaf)
        W q hAffine (hW.symm ▸ hV q hq)
    let HX := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n
    let eX := HX.mapIso ((cechComplexFunctor W.obj).mapIso (structureSectionsOverForgetIso iX))
    have hUnder : IsZero (E_X.obj (((cechComplexFunctor W.obj).obj PX).homology n)) :=
      hX.of_iso ((mapFiniteCechHomologyIso W.obj PX E_X n).symm ≪≫ eX)
    have hModule : IsZero (((cechComplexFunctor W.obj).obj PX).homology n) := by
      rw [IsZero.iff_id_eq_zero]
      apply E_X.map_injective
      rw [E_X.map_id, E_X.map_zero]
      exact hUnder.eq_of_src _ _
    have hTensor : IsZero (((cechComplexFunctor W.obj).obj (PX ⋙ G)).homology n) :=
      (G.map_isZero hModule).of_iso (mapFiniteCechHomologyIso W.obj PX G n)
    let H_T := HomologicalComplex.homologyFunctor (ModuleCat Γ(T, ⊤)) (ComplexShape.up ℕ) n
    let eT := H_T.mapIso ((cechComplexFunctor W.obj).mapIso
      (structureSectionsBaseChangeIso_of_noetherian H)) ≪≫
      H_T.mapIso (cechPreimageIso g.base W.obj PY)
    have hModuleY : IsZero (((cechComplexFunctor C.obj).obj PY).homology n) :=
      hTensor.of_iso eT.symm
    let eY := HX.mapIso ((cechComplexFunctor C.obj).mapIso (structureSectionsOverForgetIso iY))
    exact (E_Y.map_isZero hModuleY).of_iso
      (eY.symm ≪≫ mapFiniteCechHomologyIso C.obj PY E_Y n)

/-- Positive global structure cohomology vanishing of a separated
Noetherian scheme is preserved by flat affine base change. -/
theorem isZero_structureHgroup_of_affine_flat_baseChange
    {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) [IsAffine S] [IsAffine T] [Flat f]
    [NoetherianSpace X] [X.IsSeparated]
    (hV : ∀ i : ℕ, 0 < i → IsZero (Hgroup X.ringCatSheaf ⊤ i
      (SheafOfModules.unit X.ringCatSheaf))) (i : ℕ) (hi : 0 < i) :
    IsZero (Hgroup Y.ringCatSheaf ⊤ i (SheafOfModules.unit Y.ringCatSheaf)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let C := X.affineCover.finiteSubcover
  let W : OpenCover X := {
    ι := C.I₀
    carrier := ⊤
    obj := fun i ↦ (C.f i).opensRange
    iSup_eq := C.iSup_opensRange
  }
  refine isZero_structureHgroup_succ_of_affine_flat_baseChange H W rfl ?_ p
    (fun q _ ↦ hV (q + 1) (Nat.succ_pos q))
  intro q a
  rw [inter_eq_iInf]
  exact IsAffineOpen.iInf fun j ↦ isAffineOpen_opensRange (C.f (a j))

end QtSelection.Geometry.Cohomology
