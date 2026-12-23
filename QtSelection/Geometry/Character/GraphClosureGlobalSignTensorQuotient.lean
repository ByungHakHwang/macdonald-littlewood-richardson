import QtSelection.Geometry.Canonical.SchemeModuleAffineTensorSections
import QtSelection.Geometry.Canonical.AffineCoherentPushforward
import QtSelection.Geometry.Cohomology.StructureUnitQuasicoherent

/-!
# The canonical tensor quotient on affine graph charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}}

/-- The structure module is a left unit for the native tensor product. -/
def schemeModuleTensorLeftUnitIso (L : X.Modules) :
    schemeModuleTensor (SheafOfModules.unit X.ringCatSheaf) L ≅ L :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (λ_ (L.val : PresheafOfModulesOfCommRing.{u} X.presheaf)) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app L

@[simp]
theorem schemeModuleTensorLeftUnitIso_hom_section (L : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (x : Γ(L, U)) :
    (schemeModuleTensorLeftUnitIso L).hom.app U
      (schemeModuleTensorSection (SheafOfModules.unit X.ringCatSheaf) L U r x) = r • x := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let W := schemeModuleTensorPresheaf (SheafOfModules.unit X.ringCatSheaf) L
  let e : W ≅ L.val := λ_ (L.val : PresheafOfModulesOfCommRing.{u} X.presheaf)
  let g := (schemeModuleTensorLeftUnitIso L).hom
  have hg : g = (A.homEquiv W L).symm e.hom := by
    rw [A.homEquiv_counit]
    rfl
  have h : A.unit.app W ≫ g.val = e.hom := calc
    _ = A.homEquiv W L g := (A.homEquiv_unit W L g).symm
    _ = e.hom := by rw [hg, Equiv.apply_symm_apply]
  change (A.unit.app W ≫ g.val).app (op U) (r ⊗ₜ[Γ(X, U)] x) = _
  rw [h]
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply (R := Γ(X, U))
    (M := L.val.obj (op U)) r x

/-- The direct image of the structure module of the subscheme. -/
abbrev schemeClosedStructureModule (j : Y ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward j).obj (SheafOfModules.unit Y.ringCatSheaf)

/-- The canonical restriction to a closed subscheme, tensored with a module. -/
def schemeModuleClosedTensorQuotient (j : Y ⟶ X) (L : X.Modules) :
    L ⟶ schemeModuleTensor (schemeClosedStructureModule j) L :=
  (schemeModuleTensorLeftUnitIso L).inv ≫
    schemeModuleTensorMap (SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom) (𝟙 L)

@[simp]
theorem schemeModuleClosedTensorQuotient_app_smul (j : Y ⟶ X) (L : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (x : Γ(L, U)) :
    (schemeModuleClosedTensorQuotient j L).app U (r • x) =
      schemeModuleTensorSection (schemeClosedStructureModule j) L U (j.app U r) x := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let e := schemeModuleTensorLeftUnitIso L
  let q : O ⟶ schemeClosedStructureModule j :=
    SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  let z := schemeModuleTensorSection O L U r x
  have h : e.hom.app U z = r • x := schemeModuleTensorLeftUnitIso_hom_section L U r x
  have h' : e.inv.app U (r • x) = z := by
    rw [← h]
    exact congrArg (fun (f : schemeModuleTensor O L ⟶ schemeModuleTensor O L) ↦ f.app U z)
      e.hom_inv_id
  change (schemeModuleTensorMap q (𝟙 L)).app U (e.inv.app U (r • x)) = _
  rw [h', schemeModuleTensorMap_app_tensorSection]
  rfl

/-- An affine line frame identifies the tensor sections with the other factor's sections. -/
def schemeModuleFramedTensorSectionsEquiv (M L : X.Modules) [M.IsQuasicoherent] [L.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(L, U)) :
    Γ(schemeModuleTensor M L, U) ≃ₗ[Γ(X, U)] Γ(M, U) :=
  (schemeModuleAffineTensorSectionsIso M L hU).toLinearEquiv.symm.trans
    ((TensorProduct.congr (LinearEquiv.refl Γ(X, U) Γ(M, U)) e.symm).trans
      (TensorProduct.rid Γ(X, U) Γ(M, U)))

@[simp]
theorem schemeModuleFramedTensorSectionsEquiv_section (M L : X.Modules)
    [M.IsQuasicoherent] [L.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(L, U)) (m : Γ(M, U)) (x : Γ(L, U)) :
    schemeModuleFramedTensorSectionsEquiv M L hU e (schemeModuleTensorSection M L U m x) =
      e.symm x • m := by
  let T := (schemeModuleAffineTensorSectionsIso M L hU).toLinearEquiv
  have h : T.symm (schemeModuleTensorSection M L U m x) = m ⊗ₜ[Γ(X, U)] x := by
    apply T.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (schemeModuleAffineTensorSectionsIso_hom_tmul M L hU m x).symm
  change (TensorProduct.rid Γ(X, U) Γ(M, U))
    ((TensorProduct.congr (LinearEquiv.refl Γ(X, U) Γ(M, U)) e.symm)
      (T.symm (schemeModuleTensorSection M L U m x))) = _
  rw [h, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul]

/-- Tensoring two quasi-coherent module sheaves gives a quasi-coherent module sheaf. -/
theorem schemeModuleTensor_isQuasicoherent (M L : X.Modules)
    [M.IsQuasicoherent] [L.IsQuasicoherent] : (schemeModuleTensor M L).IsQuasicoherent := by
  apply Scheme.Modules.isQuasicoherent_of_affineSpecRestrictions
  intro W hW
  let e := schemeModuleTensorRestrictIso hW.fromSpec M L ≪≫
    schemeModuleTensorCongrIso (quasicoherentRestrictFromSpecIsoTildeSections M hW)
      (quasicoherentRestrictFromSpecIsoTildeSections L hW) ≪≫
    schemeModuleTensorTildeIso (ModuleCat.of Γ(X, W) Γ(M, W)) (ModuleCat.of Γ(X, W) Γ(L, W))
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, W)).ringCatSheaf).prop_of_iso e.symm
    (by infer_instance)

/-- An affine closed structure direct image is quasi-coherent. -/
theorem schemeClosedStructureModule_isQuasicoherent (j : Y ⟶ X) [IsAffineHom j] :
    (schemeClosedStructureModule j).IsQuasicoherent := by
  let _ := Cohomology.structureUnit_isQuasicoherent Y
  exact isQuasicoherent_affinePushforward j (SheafOfModules.unit Y.ringCatSheaf)

section Closed

set_option hygiene false
local notation "J" => RingHom.ker (j.app U).hom
local notation "R" => Γ(X, U)
set_option hygiene true

variable (j : Y ⟶ X) [IsClosedImmersion j] (L : X.Modules) [L.IsQuasicoherent]
  {U : X.Opens} (hU : IsAffineOpen U) (e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(L, U))

local notation "G" => schemeClosedStructureModule j
local notation "T" => schemeModuleTensor G L

local instance : (G).IsQuasicoherent := schemeClosedStructureModule_isQuasicoherent j

include hU

/-- In a line frame the native tensor quotient is the closed immersion's ring map. -/
theorem schemeModuleClosedTensorQuotient_app_frame (r : R) :
    schemeModuleFramedTensorSectionsEquiv (G) L hU e
      ((schemeModuleClosedTensorQuotient j L).app U (e r)) =
      (show Γ(G, U) from j.app U r) := by
  have he : e r = r • e 1 := by
    rw [← e.map_smul, smul_eq_mul, mul_one]
  rw [he, schemeModuleClosedTensorQuotient_app_smul, schemeModuleFramedTensorSectionsEquiv_section,
    LinearEquiv.symm_apply_apply, one_smul]

/-- The native tensor quotient is surjective on a framed affine open and has kernel the graph ideal. -/
theorem schemeModuleClosedTensorQuotient_app_surjective_kernel :
    Function.Surjective ((schemeModuleClosedTensorQuotient j L).app U) ∧
      ∀ r : R, (schemeModuleClosedTensorQuotient j L).app U (e r) = 0 ↔ r ∈ J := by
  let E := schemeModuleFramedTensorSectionsEquiv (G) L hU e
  have hc (r : R) : E ((schemeModuleClosedTensorQuotient j L).app U (e r)) =
      (show Γ(G, U) from j.app U r) := schemeModuleClosedTensorQuotient_app_frame j L hU e r
  have h0 (r : R) : (schemeModuleClosedTensorQuotient j L).app U (e r) = 0 ↔
      (show Γ(G, U) from j.app U r) = 0 := by
    constructor
    · intro hr
      rw [← hc r, hr, map_zero]
    · intro hr
      apply E.injective
      rw [hc r, hr, map_zero]
  refine ⟨?_, fun r ↦ (h0 r).trans (RingHom.mem_ker (f := (j.app U).hom)).symm⟩
  intro z
  obtain ⟨r, hr⟩ := j.app_surjective U hU (show Γ(Y, j ⁻¹ᵁ U) from E z)
  exact ⟨e r, E.injective ((hc r).trans hr)⟩

end Closed

end QtSelection.Geometry.Canonical
