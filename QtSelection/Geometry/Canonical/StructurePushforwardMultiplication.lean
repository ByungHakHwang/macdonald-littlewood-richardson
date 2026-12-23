import QtSelection.Geometry.Canonical.AffinePushforwardDualSections
import QtSelection.Geometry.Canonical.SchemeModuleDualHomAffineOpen
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenCohomology
import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforwardNaturality

/-!
# Multiplication and determinant-valued pairings on structure direct images
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Cohomology PresheafOfModules

universe u v

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section Currying

variable {X : Scheme.{u}} {H M L : X.Modules}
  (a : schemeModuleTensor H M ⟶ L)

local notation "S" => PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

private def pairingOnPresheaf : schemeModuleTensorPresheaf H M ⟶ L.val :=
  (S).unit.app (schemeModuleTensorPresheaf H M) ≫ a.val

private def tensorCurryFamily (U : X.Opens) (x : Γ(H, U)) :
    Γ(schemeModuleInternalHom M L, U) :=
  ⟨fun V i ↦ ((pairingOnPresheaf a).app V).hom.comp (TensorProduct.mk (X.presheaf.obj V)
    (H.val.obj V) (M.val.obj V) (H.val.map i x)), by
      intro V W i j y
      change L.val.map j ((pairingOnPresheaf a).app V (H.val.map i x ⊗ₜ[X.presheaf.obj V] y)) =
        (pairingOnPresheaf a).app W (H.val.map (i ≫ j) x ⊗ₜ[X.presheaf.obj W] M.val.map j y)
      refine (PresheafOfModules.naturality_apply (pairingOnPresheaf a) j _).symm.trans ?_
      apply congrArg ((pairingOnPresheaf a).app W)
      rw [H.val.map_comp_apply]
      rfl⟩

private theorem tensorCurryFamily_apply (U : X.Opens) (x : Γ(H, U))
    {V : X.Opensᵒᵖ} (i : op U ⟶ V) (y : M.val.obj V) :
    (tensorCurryFamily a U x).1 i y =
      (pairingOnPresheaf a).app V (H.val.map i x ⊗ₜ[X.presheaf.obj V] y) := rfl

private def tensorCurryComponent (U : X.Opens) :
    H.val.obj (op U) ⟶ (schemeModuleInternalHom M L).val.obj (op U) := by
  refine ModuleCat.ofHom (X := H.val.obj (op U)) (Y := (schemeModuleInternalHom M L).val.obj (op U)) {
    toFun := tensorCurryFamily a U
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    apply InternalHom.naturalFamilies_ext
    intro V i z
    change _ = (tensorCurryFamily a U x).1 i z + (tensorCurryFamily a U y).1 i z
    simp only [tensorCurryFamily_apply, map_add, TensorProduct.add_tmul]
  · intro r x
    apply InternalHom.naturalFamilies_ext
    intro V i z
    change _ = X.presheaf.map i r • (tensorCurryFamily a U x).1 i z
    simp only [tensorCurryFamily_apply]
    let y : H.val.obj V := H.val.map i x
    let s : X.presheaf.obj V := X.presheaf.map i r
    have hy : (show H.val.obj V from H.val.map i (r • x)) = s • y := H.val.map_smul i r x
    exact (congrArg (fun w : H.val.obj V ↦ (pairingOnPresheaf a).app V
      (w ⊗ₜ[X.presheaf.obj V] z)) hy).trans
      ((congrArg ((pairingOnPresheaf a).app V) (TensorProduct.smul_tmul' s y z).symm).trans
        (((pairingOnPresheaf a).app V).hom.map_smul s (y ⊗ₜ[X.presheaf.obj V] z)))

/-- The line-valued analogue of currying into the internal dual. -/
def schemeModuleTensorCurry : H ⟶ schemeModuleInternalHom M L :=
  ⟨{
    app U := tensorCurryComponent a U.unop
    naturality {U V} i := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply InternalHom.naturalFamilies_ext
      intro W j y
      change (tensorCurryFamily a V.unop (H.val.map i x)).1 j y =
        (tensorCurryFamily a U.unop x).1 (i ≫ j) y
      rw [tensorCurryFamily_apply, tensorCurryFamily_apply, H.val.map_comp_apply] }⟩

/-- Currying recovers the pairing on actual tensor sections. -/
@[simp]
theorem schemeModuleTensorCurry_app_eval (U : X.Opens) (x : Γ(H, U)) (y : Γ(M, U)) :
    schemeModuleInternalHomSectionEval M L U ((schemeModuleTensorCurry a).app U x) y =
      a.app U (schemeModuleTensorSection H M U x y) := by
  change (tensorCurryFamily a U x).1 (𝟙 (op U)) y = _
  rw [tensorCurryFamily_apply, H.val.map_id]
  rfl

end Currying

section StructureMultiplication

variable {X Y : Scheme.{u}} (q : Y ⟶ X)

local notation "DirectImage" => (Scheme.Modules.pushforward q).obj (structureModule Y)
local notation "S" => PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

/-- Bilinear multiplication of the actual structure sections on the
preimage of an open, with scalars restricted along the structural map. -/
def structurePushforwardSectionMultiplication (U : X.Opens) :
    Γ(DirectImage, U) →ₗ[Γ(X, U)] Γ(DirectImage, U) →ₗ[Γ(X, U)] Γ(DirectImage, U) := by
  letI : Algebra Γ(X, U) Γ(Y, q ⁻¹ᵁ U) := (q.app U).hom.toAlgebra
  let e := affineStructurePushforwardSectionsEquiv (U := U) q
  exact (LinearEquiv.arrowCongr e (LinearEquiv.arrowCongr e e)).symm
    (LinearMap.mul Γ(X, U) Γ(Y, q ⁻¹ᵁ U))

@[simp]
theorem structurePushforwardSectionMultiplication_apply (U : X.Opens)
    (x y : Γ(DirectImage, U)) :
    (show Γ(Y, q ⁻¹ᵁ U) from structurePushforwardSectionMultiplication q U x y) =
      (show Γ(Y, q ⁻¹ᵁ U) from x) * (show Γ(Y, q ⁻¹ᵁ U) from y) := rfl

private def structurePushforwardMultiplicationPresheaf :
    schemeModuleTensorPresheaf DirectImage DirectImage ⟶ (DirectImage).val where
  app U := ModuleCat.ofHom
    (X := (schemeModuleTensorPresheaf DirectImage DirectImage).obj U)
    (Y := (DirectImage).val.obj U)
    (TensorProduct.lift (structurePushforwardSectionMultiplication q U.unop))
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    change TensorProduct.lift (structurePushforwardSectionMultiplication q V.unop)
        ((show Γ(DirectImage, V.unop) from (DirectImage).val.map i x) ⊗ₜ[Γ(X, V.unop)]
          (show Γ(DirectImage, V.unop) from (DirectImage).val.map i y)) =
      (DirectImage).val.map i (TensorProduct.lift (structurePushforwardSectionMultiplication q U.unop)
        ((show Γ(DirectImage, U.unop) from x) ⊗ₜ[Γ(X, U.unop)] (show Γ(DirectImage, U.unop) from y)))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    let j := ((Opens.map q.base).map i.unop).op
    let a : Γ(Y, q ⁻¹ᵁ U.unop) := x
    let b : Γ(Y, q ⁻¹ᵁ U.unop) := y
    change Y.presheaf.map j a * Y.presheaf.map j b = Y.presheaf.map j (a * b)
    exact ((Y.presheaf.map j).hom.map_mul a b).symm

/-- The original multiplication on the structure direct-image algebra. -/
def structurePushforwardMultiplication :
    schemeModuleTensor DirectImage DirectImage ⟶ DirectImage :=
  ((S).homEquiv (schemeModuleTensorPresheaf DirectImage DirectImage) DirectImage).symm
    (structurePushforwardMultiplicationPresheaf q)

@[simp]
theorem structurePushforwardMultiplication_app (U : X.Opens) (x y : Γ(DirectImage, U)) :
    (structurePushforwardMultiplication q).app U (schemeModuleTensorSection DirectImage DirectImage U x y) =
      structurePushforwardSectionMultiplication q U x y := by
  let T := schemeModuleTensorPresheaf DirectImage DirectImage
  let μ := structurePushforwardMultiplication q
  let p := structurePushforwardMultiplicationPresheaf q
  have hp : (S).unit.app T ≫ μ.val = p :=
    ((S).homEquiv_unit T DirectImage μ).symm.trans (((S).homEquiv T DirectImage).apply_symm_apply p)
  change ((S).unit.app T ≫ μ.val).app (op U) (x ⊗ₜ[Γ(X, U)] y) = _
  rw [hp]
  exact TensorProduct.lift.tmul x y

variable {L : X.Modules} (τ : (Scheme.Modules.pushforward q).obj (structureModule Y) ⟶ L)

/-- A determinant-valued functional paired after multiplication. -/
def structurePushforwardProductPairing : schemeModuleTensor DirectImage DirectImage ⟶ L :=
  structurePushforwardMultiplication q ≫ τ

/-- The genuine affine section pairing induced by the functional. -/
def structurePushforwardSectionProductPairing (U : X.Opens) :
    Γ(DirectImage, U) →ₗ[Γ(X, U)] Γ(DirectImage, U) →ₗ[Γ(X, U)] Γ(L, U) :=
  (structurePushforwardSectionMultiplication q U).compr₂ₛₗ (τ.val.app (op U)).hom

@[simp]
theorem structurePushforwardProductPairing_app (U : X.Opens) (x y : Γ(DirectImage, U)) :
    (structurePushforwardProductPairing q τ).app U (schemeModuleTensorSection DirectImage DirectImage U x y) =
      structurePushforwardSectionProductPairing q τ U x y := by
  rw [structurePushforwardProductPairing, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    structurePushforwardMultiplication_app]
  rfl

/-- The pairing adjoint takes a section to multiplication by it followed
by the determinant-valued functional. -/
def structurePushforwardProductPairingAdjoint : DirectImage ⟶ schemeModuleInternalHom DirectImage L :=
  schemeModuleTensorCurry (structurePushforwardProductPairing q τ)

@[simp]
theorem structurePushforwardProductPairingAdjoint_app_eval (U : X.Opens) (x y : Γ(DirectImage, U)) :
    schemeModuleInternalHomSectionEval DirectImage L U ((structurePushforwardProductPairingAdjoint q τ).app U x) y =
      structurePushforwardSectionProductPairing q τ U x y := by
  exact (schemeModuleTensorCurry_app_eval (structurePushforwardProductPairing q τ) U x y).trans
    (structurePushforwardProductPairing_app q τ U x y)

/-- Semilinear coordinate comparisons allow perfectness to be checked on
the chart algebra and determinant coordinate module. -/
theorem structurePushforwardSectionProductPairing_bijective_of_coordinates
    (U : X.Opens) {R T W : Type u} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup W] [Module R W] (r : Γ(X, U) ≃+* R)
    [RingHomInvPair r.toRingHom r.symm.toRingHom] [RingHomInvPair r.symm.toRingHom r.toRingHom]
    (e : Γ(DirectImage, U) ≃ₛₗ[r.toRingHom] T)
    (d : Γ(L, U) ≃ₛₗ[r.toRingHom] W) (b : T →ₗ[R] T →ₗ[R] W)
    (h : ∀ x y, d (structurePushforwardSectionProductPairing q τ U x y) = b (e x) (e y))
    (hb : Function.Bijective b) :
    Function.Bijective (structurePushforwardSectionProductPairing q τ U) := by
  let c : (Γ(DirectImage, U) →ₗ[Γ(X, U)] Γ(L, U)) ≃ₛₗ[r.toRingHom] (T →ₗ[R] W) :=
    LinearEquiv.arrowCongr e d
  have hc : ⇑c ∘ ⇑(structurePushforwardSectionProductPairing q τ U) = ⇑b ∘ ⇑e := by
    funext x
    apply LinearMap.ext
    intro y
    change d (structurePushforwardSectionProductPairing q τ U x (e.symm y)) = b (e x) y
    rw [h, e.apply_symm_apply]
  apply (c.bijective.of_comp_iff' (structurePushforwardSectionProductPairing q τ U)).mp
  rw [hc]
  exact hb.comp e.bijective

/-- Passing to an isomorphic value module preserves perfection of a section pairing. -/
theorem structurePushforwardSectionProductPairing_bijective_of_postcompIso
    {N : X.Modules} (e : L ≅ N) (U : X.Opens)
    (hPair : Function.Bijective (structurePushforwardSectionProductPairing q τ U)) :
    Function.Bijective (structurePushforwardSectionProductPairing q (τ ≫ e.hom) U) := by
  let E : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(N, U) :=
    ((schemeModuleSectionsOnOpen U).mapIso e).toLinearEquiv
  let c : (Γ(DirectImage, U) →ₗ[Γ(X, U)] Γ(L, U)) ≃ₗ[Γ(X, U)]
      (Γ(DirectImage, U) →ₗ[Γ(X, U)] Γ(N, U)) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl Γ(X, U) Γ(DirectImage, U)) E
  have h : ⇑(structurePushforwardSectionProductPairing q (τ ≫ e.hom) U) =
      ⇑c ∘ ⇑(structurePushforwardSectionProductPairing q τ U) := by
    funext x
    apply LinearMap.ext
    intro y
    rfl
  rw [h]
  exact c.bijective.comp hPair

/-- Perfection on one affine open gives bijectivity of the adjoint on
its section modules. -/
theorem structurePushforwardProductPairingAdjoint_app_bijective
    [((Scheme.Modules.pushforward q).obj (structureModule Y)).IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U)
    (hPair : Function.Bijective (structurePushforwardSectionProductPairing q τ U)) :
    Function.Bijective ((structurePushforwardProductPairingAdjoint q τ).app U) := by
  let a := structurePushforwardProductPairingAdjoint q τ
  let e := schemeModuleInternalHomAffineOpenEquiv DirectImage L U hU
  have he : ⇑e ∘ ⇑(a.app U) = ⇑(structurePushforwardSectionProductPairing q τ U) := by
    funext x
    apply LinearMap.ext
    intro y
    exact structurePushforwardProductPairingAdjoint_app_eval q τ U x y
  apply (e.bijective.of_comp_iff' (a.app U)).mp
  rw [he]
  exact hPair

private theorem quasicoherentMorphism_isIso_of_affineCover
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (a : M ⟶ N) {ι : Type v}
    (U : ι → X.Opens) (hCover : iSup U = ⊤) (hU : ∀ i, IsAffineOpen (U i))
    (h : ∀ i, Function.Bijective (a.app (U i))) : IsIso a := by
  apply moduleMorphism_isIso_of_restrictCover U hCover a
  intro i
  let W := U i
  let hW := hU i
  let j := hW.fromSpec
  let J := Scheme.Modules.restrictFunctor j
  let eM := quasicoherentRestrictFromSpecIsoTildeSections M hW
  let eN := quasicoherentRestrictFromSpecIsoTildeSections N hW
  let : IsIso (a.val.app (op W)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h i)
  have hComp : IsIso (J.map a ≫ eN.hom) := by
    rw [quasicoherentRestrictFromSpecIsoTildeSections_hom_naturality hW a]
    infer_instance
  let : IsIso (J.map a) := IsIso.of_isIso_comp_right (J.map a) eN.hom
  let b := hW.isoSpec.hom
  let I := Scheme.Modules.restrictFunctor b
  let R := Scheme.Modules.restrictFunctor W.ι
  let η : R ≅ J ⋙ I :=
    (Scheme.Modules.restrictFunctorCongr hW.isoSpec_hom_fromSpec).symm ≪≫
      Scheme.Modules.restrictFunctorComp b j
  have hRestrict : IsIso (R.map a ≫ η.hom.app N) := by
    rw [η.hom.naturality a]
    change IsIso (η.hom.app M ≫ I.map (J.map a))
    infer_instance
  exact IsIso.of_isIso_comp_right (R.map a) (η.hom.app N)

/-- Perfectness of the actual section pairing on an affine cover makes
its adjoint into the internal Hom an isomorphism. -/
theorem structurePushforwardProductPairingAdjoint_isIso_of_affineCover
    [((Scheme.Modules.pushforward q).obj (structureModule Y)).IsQuasicoherent]
    [(schemeModuleInternalHom ((Scheme.Modules.pushforward q).obj (structureModule Y)) L).IsQuasicoherent]
    {ι : Type v} (B : ι → X.Opens) (hCover : iSup B = ⊤) (hAff : ∀ i, IsAffineOpen (B i))
    (hPair : ∀ i, Function.Bijective (structurePushforwardSectionProductPairing q τ (B i))) :
    IsIso (structurePushforwardProductPairingAdjoint q τ) :=
  quasicoherentMorphism_isIso_of_affineCover (structurePushforwardProductPairingAdjoint q τ) B hCover hAff
    (fun i ↦ structurePushforwardProductPairingAdjoint_app_bijective q τ (B i) (hAff i) (hPair i))

end StructureMultiplication

end QtSelection.Geometry.Canonical
