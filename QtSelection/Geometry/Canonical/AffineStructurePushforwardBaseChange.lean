import QtSelection.Geometry.Canonical.TildePullbackAffineBase
import QtSelection.Geometry.Canonical.AffineSheafificationEvaluation
import QtSelection.Geometry.Canonical.AffineCoherentPushforward
import QtSelection.Geometry.Cohomology.StructureUnitQuasicoherent
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Ordinary structure direct images under affine base change

For an affine morphism over an affine base, the associated module of its
global structure sections pulls back to the actual direct image in the
Cartesian square. On a pure tensor, the comparison is the product of the two
structure ring maps. The affine opens of the new base suffice for descent.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {Y X' Y' : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of R)} {j : X' ⟶ Spec (CommRingCat.of R)}
  {q : Y' ⟶ X'} {g : Y' ⟶ Y} (H : IsPullback g q p j)

private abbrev baseSectionHom {V : Scheme.{u}} (a : V ⟶ Spec (CommRingCat.of R))
    (U : V.Opens) : CommRingCat.of R ⟶ Γ(V, U) :=
  (affineBaseSections R a).app (op U)

private abbrev sourceSectionMap (q : Y' ⟶ X') (g : Y' ⟶ Y) (U : X'.Opens) :
    Γ(Y, ⊤) ⟶ Γ(Y', q ⁻¹ᵁ U) :=
  g.appLE ⊤ (q ⁻¹ᵁ U) le_top

private theorem baseSectionHom_appLE {V : Scheme.{u}} (a : V ⟶ Spec (CommRingCat.of R))
    (U : V.Opens) :
    baseSectionHom a U =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ a.appLE ⊤ U le_top := rfl

include H in
private theorem affineStructureSectionSquare (U : X'.Opens) :
    baseSectionHom j U ≫ q.app U = baseSectionHom p ⊤ ≫ sourceSectionMap q g U := by
  rw [baseSectionHom_appLE, baseSectionHom_appLE]
  simp only [Category.assoc, sourceSectionMap]
  rw [q.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, H.w]

/-- The tensor comparison on the structure rings of the projection square. -/
def affineStructureSectionBaseChange (U : X'.Opens) :
    letI := (affineBaseSectionRingHom j (op U)).toAlgebra
    letI := (affineBaseSectionRingHom p (op ⊤)).toAlgebra
    Γ(X', U) ⊗[R] Γ(Y, ⊤) →+* Γ(Y', q ⁻¹ᵁ U) :=
  letI := (affineBaseSectionRingHom j (op U)).toAlgebra
  letI := (affineBaseSectionRingHom p (op ⊤)).toAlgebra
  ((CommRingCat.isPushout_tensorProduct R Γ(X', U) Γ(Y, ⊤)).desc
    (q.app U) (sourceSectionMap q g U) (affineStructureSectionSquare H U)).hom

@[simp]
theorem affineStructureSectionBaseChange_tmul (U : X'.Opens) (a : Γ(X', U)) (b : Γ(Y, ⊤)) :
    letI := (affineBaseSectionRingHom j (op U)).toAlgebra
    letI := (affineBaseSectionRingHom p (op ⊤)).toAlgebra
    affineStructureSectionBaseChange H U (a ⊗ₜ[R] b) =
      q.app U a * sourceSectionMap q g U b := by
  let _ := (baseSectionHom j U).hom.toAlgebra
  let _ := (baseSectionHom p ⊤).hom.toAlgebra
  let s := CommRingCat.isPushout_tensorProduct R Γ(X', U) Γ(Y, ⊤)
  let d := s.desc (q.app U) (sourceSectionMap q g U) (affineStructureSectionSquare H U)
  have hL := congrArg (fun k : Γ(X', U) ⟶ Γ(Y', q ⁻¹ᵁ U) ↦ k.hom a)
    (s.inl_desc (q.app U) (sourceSectionMap q g U) (affineStructureSectionSquare H U))
  have hR := congrArg (fun k : Γ(Y, ⊤) ⟶ Γ(Y', q ⁻¹ᵁ U) ↦ k.hom b)
    (s.inr_desc (q.app U) (sourceSectionMap q g U) (affineStructureSectionSquare H U))
  change d.hom (a ⊗ₜ[R] (1 : Γ(Y, ⊤))) = q.app U a at hL
  change d.hom ((1 : Γ(X', U)) ⊗ₜ[R] b) = sourceSectionMap q g U b at hR
  change d.hom (a ⊗ₜ[R] b) = _
  rw [show (a ⊗ₜ[R] b) = (a ⊗ₜ[R] (1 : Γ(Y, ⊤))) * ((1 : Γ(X', U)) ⊗ₜ[R] b) by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
  exact (map_mul d.hom _ _).trans (congrArg₂ HMul.hMul hL hR)

include H in
private theorem affineStructureSectionIsPushout [IsAffine Y] (U : X'.Opens) (hU : IsAffineOpen U) :
    IsPushout (baseSectionHom j U) (baseSectionHom p ⊤) (q.app U)
      (sourceSectionMap q g U) := by
  have hY : q ⁻¹ᵁ U = g ⁻¹ᵁ (⊤ : Y.Opens) ⊓ q ⁻¹ᵁ U := by simp
  have hC : U ≤ j ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have hA : (⊤ : Y.Opens) ≤ p ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have h := (isIso_pushoutSection_iff H hC hA hY).mp
    (isIso_pushoutSection_of_isAffineOpen H hC hA hY (isAffineOpen_top _) hU (isAffineOpen_top _))
  refine h.flip.of_iso' (Scheme.ΓSpecIso (CommRingCat.of R)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    rfl
  · rw [Iso.refl_hom, Category.comp_id]
    rfl
  · simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
      (Scheme.Hom.appLE_eq_app (f := q) (U := U))
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, sourceSectionMap]

/-- The ring comparison is bijective on an affine open for an affine source. -/
theorem affineStructureSectionBaseChange_bijective [IsAffine Y] (U : X'.Opens)
    (hU : IsAffineOpen U) :
    letI := (affineBaseSectionRingHom j (op U)).toAlgebra
    letI := (affineBaseSectionRingHom p (op ⊤)).toAlgebra
    Function.Bijective (affineStructureSectionBaseChange H U) := by
  let _ := (baseSectionHom j U).hom.toAlgebra
  let _ := (baseSectionHom p ⊤).hom.toAlgebra
  let e := (CommRingCat.isPushout_tensorProduct R Γ(X', U) Γ(Y, ⊤)).isoIsPushout
    Γ(X', U) Γ(Y, ⊤) (affineStructureSectionIsPushout H U hU)
  exact e.commRingCatIsoToRingEquiv.bijective

private abbrev pushedStructure {V W : Scheme.{u}} (f : V ⟶ W) : W.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit V.ringCatSheaf)

/-- The global structure ring of the affine source, with the given base action. -/
abbrev affineStructureCoefficientModule (p : Y ⟶ Spec (CommRingCat.of R)) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (affineBaseSectionRingHom p (op ⊤))).obj
    (ModuleCat.of Γ(Y, ⊤) Γ(Y, ⊤))

local notation "M" => affineStructureCoefficientModule p
local notation "P" => affineBaseTensorPresheaf j M
local notation "N" => pushedStructure q
local notation "a[" U "]" => affineBaseSectionRingHom j (op U)

private def affineStructureTensorToSections (U : X'.Opens) :
    (P).obj (op U) ⟶ (N).val.obj (op U) := by
  letI := (a[U]).toAlgebra
  letI := (affineBaseSectionRingHom p (op ⊤)).toAlgebra
  let d := affineStructureSectionBaseChange H U
  have hs (a : Γ(X', U)) (x : Γ(X', U) ⊗[R] Γ(Y, ⊤)) :
      d (a • x) = q.app U a * d x := by
    rw [Algebra.smul_def, map_mul]
    congr 1
    change affineStructureSectionBaseChange H U (a ⊗ₜ[R] (1 : Γ(Y, ⊤))) = q.app U a
    rw [affineStructureSectionBaseChange_tmul, map_one, mul_one]
  let D := (P).obj (op U)
  let C := (N).val.obj (op U)
  let L : D →ₗ[X'.ringCatSheaf.obj.obj (op U)] C :=
    { toFun := d
      map_add' := map_add d
      map_smul' := fun a x ↦ hs a x }
  exact ConcreteCategory.ofHom (X := D) (Y := C) L

private theorem affineStructureTensorToSections_tmul (U : X'.Opens) (r : Γ(X', U)) (b : M) :
    affineStructureTensorToSections H U (r ⊗ₜ[R,a[U]] b) =
      q.app U r * sourceSectionMap q g U b :=
  affineStructureSectionBaseChange_tmul H U r b

/-- The tensor change of the original structure sections is a morphism
of presheaves of modules on the new base. -/
def affineStructureTensorToPushforward : P ⟶ (N).val where
  app U := affineStructureTensorToSections H U.unop
  naturality {U V} k := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro b
    change affineStructureTensorToSections H V.unop
        ((P).map k ((1 : Γ(X', U.unop)) ⊗ₜ[R,a[U.unop]] b)) =
      (N).val.map k (affineStructureTensorToSections H U.unop
        ((1 : Γ(X', U.unop)) ⊗ₜ[R,a[U.unop]] b))
    rw [affineBaseTensorPresheaf_map_tmul, map_one,
      affineStructureTensorToSections_tmul, affineStructureTensorToSections_tmul,
      map_one, map_one, one_mul, one_mul]
    let h := (Opens.map q.base).map k.unop
    have hs := g.appLE_map (U := ⊤) (V := q ⁻¹ᵁ U.unop) le_top h.op
    exact (congrArg (fun f : Γ(Y, ⊤) ⟶ Γ(Y', q ⁻¹ᵁ V.unop) ↦ f.hom b) hs).symm

/-- The tensor presheaf associated to the original structure sections
sheafifies to the actual direct image on the new base. -/
def affineStructureTensorSheafIso (cartesian : IsPullback g q p j) [IsAffine Y] :
    (PresheafOfModules.sheafification (𝟙 X'.ringCatSheaf.obj)).obj P ≅ N := by
  let B : X'.affineOpens → X'.Opens := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [show Set.range B = X'.affineOpens from Subtype.range_coe_subtype]
    exact X'.isBasis_affineOpens
  refine sheafificationIsoOfBasis B hB P N (affineStructureTensorToPushforward cartesian) ?_
  intro U
  exact affineStructureSectionBaseChange_bijective cartesian U.val U.property

/-- The affine direct image of the structure module is the associated module
sheaf of its actual global sections with the original base action. -/
def affineStructurePushforwardTildeIso (p : Y ⟶ Spec (CommRingCat.of R)) [IsAffineHom p] :
    pushedStructure p ≅ tilde (affineStructureCoefficientModule p) := by
  let E := pushedStructure p
  let O := SheafOfModules.unit Y.ringCatSheaf
  let _ : O.IsQuasicoherent := Cohomology.structureUnit_isQuasicoherent Y
  let _ : E.IsQuasicoherent := isQuasicoherent_affinePushforward p O
  let h : (moduleSpecΓFunctor (R := CommRingCat.of R)).obj E ≅
      affineStructureCoefficientModule p := (pushforwardAffineBaseΓIso p).app O
  exact (asIso E.fromTildeΓ).symm ≪≫ (tilde.functor (CommRingCat.of R)).mapIso h

/-- Ordinary pullback of the actual structure direct image commutes with this
Cartesian base change over an affine spectrum. The new base may be arbitrary. -/
def affineStructurePushforwardBaseChangeIso [IsAffineHom p] :
    (Scheme.Modules.pullback j).obj (pushedStructure p) ≅ pushedStructure q := by
  let _ : IsAffine Y := isAffine_of_isAffineHom p
  exact (Scheme.Modules.pullback j).mapIso (affineStructurePushforwardTildeIso p) ≪≫
    tildePullbackAffineBaseIso j M ≪≫ affineStructureTensorSheafIso H

private theorem affineStructureTensorSheafIso_hom_apply [IsAffine Y] (U : X'.Opens)
    (z : (P).obj (op U)) :
    (affineStructureTensorSheafIso H).hom.val.app (op U)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X'.ringCatSheaf.obj)).unit.app P).app
        (op U) z) = affineStructureTensorToSections H U z := by
  let B : X'.affineOpens → X'.Opens := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [show Set.range B = X'.affineOpens from Subtype.range_coe_subtype]
    exact X'.isBasis_affineOpens
  have hφ (V : X'.affineOpens) :
      Function.Bijective ((affineStructureTensorToPushforward H).app (op (B V))) :=
    affineStructureSectionBaseChange_bijective H V.val V.property
  have he := sheafificationIsoOfBasis_hom_toSheafify B hB P N (affineStructureTensorToPushforward H) hφ
  exact congrArg (fun f : (P).presheaf ⟶ (N).presheaf ↦ f.app (op U) z) he

/-- The section of the actual pullback represented by a pure tensor of
a new base section and an original global structure section. -/
def affineStructurePushforwardTensorSection [IsAffineHom p] (U : X'.Opens)
    (r : Γ(X', U)) (b : M) : Γ((Scheme.Modules.pullback j).obj (pushedStructure p), U) :=
  ((Scheme.Modules.pullback j).mapIso (affineStructurePushforwardTildeIso p)).inv.app U
    (tildePullbackAffineBaseSection j M U r b)

/-- The affine structure pushforward comparison on a pure tensor uses
the two actual pullback homomorphisms on regular functions. -/
@[simp]
theorem affineStructurePushforwardBaseChangeIso_hom_tensor [IsAffineHom p] (U : X'.Opens)
    (r : Γ(X', U)) (b : M) :
    (affineStructurePushforwardBaseChangeIso H).hom.app U
      (affineStructurePushforwardTensorSection (j := j) U r b) =
      q.app U r * g.appLE ⊤ (q ⁻¹ᵁ U) le_top b := by
  let _ : IsAffine Y := isAffine_of_isAffineHom p
  let e := (Scheme.Modules.pullback j).mapIso (affineStructurePushforwardTildeIso p)
  let f := tildePullbackAffineBaseIso j M
  let v := affineStructureTensorSheafIso H
  let z : (P).obj (op U) := r ⊗ₜ[R,a[U]] b
  let y := ((PresheafOfModules.sheafificationAdjunction (𝟙 X'.ringCatSheaf.obj)).unit.app P).app
    (op U) z
  change ((f.inv ≫ e.inv) ≫ (e ≪≫ f ≪≫ v).hom).app U y = _
  have he : (f.inv ≫ e.inv) ≫ (e ≪≫ f ≪≫ v).hom = v.hom := by simp
  rw [he]
  exact (affineStructureTensorSheafIso_hom_apply H U z).trans
    (affineStructureTensorToSections_tmul H U r b)

section AffineBase

variable {S T V W : Scheme.{u}} {f : V ⟶ S} {b : T ⟶ S} {f' : W ⟶ T} {c : W ⟶ V}

/-- Ordinary pullback of the structure direct image commutes with a Cartesian
square over an affine scheme. No flatness assumption on the base map is needed. -/
def structurePushforwardBaseChangeIsoOfAffine [IsAffine S] [IsAffineHom f]
    (h : IsPullback c f' f b) :
    (Scheme.Modules.pullback b).obj (pushedStructure f) ≅ pushedStructure f' := by
  let e := S.isoSpec
  let O := SheafOfModules.unit V.ringCatSheaf
  let A := (Scheme.Modules.pushforward e.hom).obj (pushedStructure f)
  have hb : IsPullback c f' (f ≫ e.hom) (b ≫ e.hom) :=
    h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp) (by simp) (by simp)
  let u : (Scheme.Modules.pullback e.hom).obj A ≅ pushedStructure f :=
    ((Scheme.Modules.restrictFunctorIsoPullback e.hom).app A).symm ≪≫
      (Scheme.Modules.restrictFunctorAdjCounitIso e.hom).app (pushedStructure f)
  exact (Scheme.Modules.pullback b).mapIso u.symm ≪≫
    (Scheme.Modules.pullbackComp b e.hom).app A ≪≫
    (Scheme.Modules.pullback (b ≫ e.hom)).mapIso ((Scheme.Modules.pushforwardComp f e.hom).app O) ≪≫
    affineStructurePushforwardBaseChangeIso hb

end AffineBase

end QtSelection.Geometry.Canonical
