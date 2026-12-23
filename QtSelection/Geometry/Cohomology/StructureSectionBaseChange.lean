module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.QuasiSeparated

/-!
# Structure sections as modules over the base and their change of scalars

The structure sections on opens of a scheme over a base form a presheaf of
modules over the global ring of the base. In a pullback of schemes this
presheaf has the canonical scalar extension comparison to the sections
over inverse image opens.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y S T : Scheme.{u}}

abbrev algebraOfStructureSections (f : X ⟶ S) (U : X.Opens) : Algebra Γ(S, ⊤) Γ(X, U) :=
  (f.appLE ⊤ U (by simp)).hom.toAlgebra

abbrev structureSectionsObj (f : X ⟶ S) (U : X.Opensᵒᵖ) : ModuleCat Γ(S, ⊤) :=
  let := algebraOfStructureSections f U.unop
  ModuleCat.of _ Γ(X, U.unop)

/-- Restriction sends structure sections to structure sections over the
same base algebra. -/
def structureSectionsRestriction (f : X ⟶ S) {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    letI := algebraOfStructureSections f U.unop
    letI := algebraOfStructureSections f V.unop
    Γ(X, U.unop) →ₐ[Γ(S, ⊤)] Γ(X, V.unop) :=
  letI := algebraOfStructureSections f U.unop
  letI := algebraOfStructureSections f V.unop
  { toRingHom := (X.presheaf.map i).hom
    commutes' := fun r ↦ congrArg (fun a : Γ(S, ⊤) ⟶ Γ(X, V.unop) ↦ a r)
      (f.appLE_map (by simp : U.unop ≤ f ⁻¹ᵁ ⊤) i) }

set_option backward.isDefEq.respectTransparency false in
/-- The structure sections of a scheme over `S` as a presheaf in
`ModuleCat Γ(S, ⊤)`. -/
@[reducible] def structureSectionsOver (f : X ⟶ S) : X.Opensᵒᵖ ⥤ ModuleCat Γ(S, ⊤) where
  obj U := structureSectionsObj f U
  map {U V} i := by
    letI := algebraOfStructureSections f U.unop
    letI := algebraOfStructureSections f V.unop
    change ModuleCat.of Γ(S, ⊤) Γ(X, U.unop) ⟶ ModuleCat.of Γ(S, ⊤) Γ(X, V.unop)
    exact ModuleCat.ofHom (structureSectionsRestriction f i).toLinearMap
  map_id U := by
    let := algebraOfStructureSections f U.unop
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a ↦ ?_
    exact congrArg (fun k : Γ(X, U.unop) ⟶ Γ(X, U.unop) ↦ k a) (X.presheaf.map_id U)
  map_comp {U V W} i j := by
    let := algebraOfStructureSections f U.unop
    let := algebraOfStructureSections f V.unop
    let := algebraOfStructureSections f W.unop
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a ↦ ?_
    exact congrArg (fun k : Γ(X, U.unop) ⟶ Γ(X, W.unop) ↦ k a) (X.presheaf.map_comp i j)

@[simp]
theorem structureSectionsOver_map_apply (f : X ⟶ S) {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (s : (structureSectionsOver f).obj U) :
    (structureSectionsOver f).map i s = X.presheaf.map i s := rfl

/-- Forgetting the base module structure recovers the usual structure
module presheaf. -/
def structureSectionsOverForgetIso (f : X ⟶ S) :
    structureSectionsOver f ⋙ forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat ≅
      Scheme.Modules.presheaf (X := X) (SheafOfModules.unit X.ringCatSheaf) := by
  refine NatIso.ofComponents
    (fun U ↦ (Iso.refl (AddCommGrpCat.of Γ(X, U.unop)))) ?_
  intro U V i
  apply ConcreteCategory.hom_ext
  intro a
  rfl

variable {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
  (H : IsPullback g iY iX f)

abbrev mapAtOpen (U : X.Opens) :
    Γ(X, U) ⟶ Γ(Y, g ⁻¹ᵁ U) := g.app U

include H in
set_option backward.isDefEq.respectTransparency false in
theorem structureSectionsBaseRingMap_comm (U : X.Opens) :
    f.appTop ≫ iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp) =
      iX.appLE ⊤ U (by simp) ≫ mapAtOpen (g := g) U := by
  change f.app (⊤ : S.Opens) ≫ iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp) =
    iX.appLE ⊤ U (by simp) ≫ g.app U
  have hf : f.appLE ⊤ ⊤ (by simp) = f.app ⊤ := by simp [Scheme.Hom.appLE]
  rw [← hf, Scheme.Hom.app_eq_appLE g]
  simp only [Scheme.Hom.appLE_comp_appLE, H.w]

def pushoutOpenComparison (U : X.Opens) :
    letI := algebraOfStructureSections iX U
    letI := (f.appTop.hom).toAlgebra
    Γ(T, ⊤) ⊗[Γ(S, ⊤)] Γ(X, U) →+* Γ(Y, g ⁻¹ᵁ U) :=
  letI := algebraOfStructureSections iX U
  letI := (f.appTop.hom).toAlgebra
  ((CommRingCat.isPushout_tensorProduct Γ(S, ⊤) Γ(T, ⊤) Γ(X, U)).desc
    (iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp)) (mapAtOpen (g := g) U) (structureSectionsBaseRingMap_comm H U)).hom

theorem pushoutOpenComparison_tmul (U : X.Opens) (a : Γ(T, ⊤)) (b : Γ(X, U)) :
    letI := algebraOfStructureSections iX U
    letI := (f.appTop.hom).toAlgebra
    pushoutOpenComparison H U (a ⊗ₜ[Γ(S, ⊤), f.appTop.hom] b) =
      iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp) a * g.app U b := by
  let := algebraOfStructureSections iX U
  let := f.appTop.hom.toAlgebra
  let h := CommRingCat.isPushout_tensorProduct Γ(S, ⊤) Γ(T, ⊤) Γ(X, U)
  let k := h.desc (iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp)) (mapAtOpen (g := g) U)
    (structureSectionsBaseRingMap_comm H U)
  have hL := congrArg (fun u : Γ(T, ⊤) ⟶ Γ(Y, g ⁻¹ᵁ U) ↦ u a)
    (h.inl_desc (iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp)) (mapAtOpen (g := g) U)
      (structureSectionsBaseRingMap_comm H U))
  have hR := congrArg (fun u : Γ(X, U) ⟶ Γ(Y, g ⁻¹ᵁ U) ↦ u b)
    (h.inr_desc (iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp)) (mapAtOpen (g := g) U)
      (structureSectionsBaseRingMap_comm H U))
  change k (a ⊗ₜ[Γ(S, ⊤), f.appTop.hom] b) = _
  change k (a ⊗ₜ[Γ(S, ⊤)] 1) = _ at hL
  change k (1 ⊗ₜ[Γ(S, ⊤)] b) = _ at hR
  rw [show (a ⊗ₜ[Γ(S, ⊤), f.appTop.hom] b) =
      (a ⊗ₜ[Γ(S, ⊤)] (1 : Γ(X, U))) * ((1 : Γ(T, ⊤)) ⊗ₜ[Γ(S, ⊤)] b) by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
  exact (map_mul k.hom _ _).trans (congrArg₂ HMul.hMul hL hR)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar extension comparison for one open. -/
def structureSectionsBaseChangeApp (U : X.Opens) :
    (ModuleCat.extendScalars (f.appTop.hom)).obj
      ((structureSectionsOver iX).obj (op U)) ⟶
      (structureSectionsOver iY).obj (op (g ⁻¹ᵁ U)) := by
  letI := algebraOfStructureSections iX U
  letI := algebraOfStructureSections iY (g ⁻¹ᵁ U)
  letI := (f.appTop.hom).toAlgebra
  let k := pushoutOpenComparison H U
  change ModuleCat.of Γ(T, ⊤) (Γ(T, ⊤) ⊗[Γ(S, ⊤)] Γ(X, U)) ⟶
    ModuleCat.of Γ(T, ⊤) Γ(Y, g ⁻¹ᵁ U)
  refine ModuleCat.ofHom {
    toFun := k
    map_add' := map_add k
    map_smul' := fun a x ↦ ?_ }
  change k (a • x) = a • k x
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  change k (a ⊗ₜ[Γ(S, ⊤), f.appTop.hom] (1 : Γ(X, U))) = _
  rw [show k = pushoutOpenComparison H U from rfl, pushoutOpenComparison_tmul, map_one, mul_one]
  rfl

@[simp]
theorem structureSectionsBaseChangeApp_tmul (U : X.Opens) (a : Γ(T, ⊤))
    (b : Γ(X, U)) :
    letI := algebraOfStructureSections iX U
    structureSectionsBaseChangeApp H U (a ⊗ₜ[Γ(S, ⊤), f.appTop.hom] b) =
      iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp) a * g.app U b :=
  pushoutOpenComparison_tmul H U a b

set_option backward.isDefEq.respectTransparency false in
/-- The structure section maps of a pullback commute with restriction
along inclusions of opens. -/
def structureSectionsBaseChange :
    structureSectionsOver iX ⋙ ModuleCat.extendScalars (f.appTop.hom) ⟶
      (Opens.map g.base).op ⋙ structureSectionsOver iY where
  app U := structureSectionsBaseChangeApp H U.unop
  naturality {U V} j := by
    let := algebraOfStructureSections iX U.unop
    let := algebraOfStructureSections iX V.unop
    apply ModuleCat.ExtendScalars.hom_ext
    intro b
    change Γ(X, U.unop) at b
    change
      structureSectionsBaseChangeApp H V.unop
        ((ModuleCat.extendScalars (f.appTop.hom)).map ((structureSectionsOver iX).map j)
          ((1 : Γ(T, ⊤)) ⊗ₜ[Γ(S, ⊤), f.appTop.hom] b)) =
      (structureSectionsOver iY).map ((Opens.map g.base).map j.unop).op
        (structureSectionsBaseChangeApp H U.unop
          ((1 : Γ(T, ⊤)) ⊗ₜ[Γ(S, ⊤), f.appTop.hom] b))
    rw [ModuleCat.ExtendScalars.map_tmul, structureSectionsBaseChangeApp_tmul,
      structureSectionsBaseChangeApp_tmul, map_one, map_one, one_mul, one_mul,
      structureSectionsOver_map_apply, structureSectionsOver_map_apply]
    exact congrArg (fun k : Γ(X, U.unop) ⟶ Γ(Y, g ⁻¹ᵁ V.unop) ↦ k b) (g.naturality j)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pushoutOpenComparison_of_isPushout (U : X.Opens)
    (h : IsPushout (f.appTop) (iX.appLE ⊤ U (by simp))
      (iY.appLE ⊤ (g ⁻¹ᵁ U) (by simp)) (mapAtOpen (g := g) U)) :
    IsIso (structureSectionsBaseChangeApp H U) := by
  let := algebraOfStructureSections iX U
  let := f.appTop.hom.toAlgebra
  let h₀ := CommRingCat.isPushout_tensorProduct Γ(S, ⊤) Γ(T, ⊤) Γ(X, U)
  let e := h₀.isoIsPushout (CommRingCat.of Γ(T, ⊤)) (CommRingCat.of Γ(X, U)) h
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (pushoutOpenComparison H U)
  exact e.commRingCatIsoToRingEquiv.bijective

set_option backward.isDefEq.respectTransparency false in
/-- The structure section comparison is an isomorphism on every affine
open of the source when both base schemes are affine. -/
theorem isIso_structureSectionsBaseChangeApp_of_isAffineOpen
    [IsAffine S] [IsAffine T] (U : X.Opens) (hU : IsAffineOpen U) :
    IsIso (structureSectionsBaseChangeApp H U) := by
  apply isIso_pushoutOpenComparison_of_isPushout
  have h : g ⁻¹ᵁ U = g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ (⊤ : T.Opens) := by simp
  have hP := (isIso_pushoutSection_iff H (by simp : (⊤ : T.Opens) ≤ f ⁻¹ᵁ ⊤)
    (by simp : U ≤ iX ⁻¹ᵁ ⊤) h).mp
      (isIso_pushoutSection_of_isAffineOpen H (by simp) (by simp) h
        (isAffineOpen_top S) (isAffineOpen_top T) hU)
  have hf : f.appLE ⊤ ⊤ (by simp) = f.appTop := by simp [Scheme.Hom.appLE]
  simp only [Scheme.Hom.appLE_eq_app, hf] at hP
  exact hP.flip

set_option backward.isDefEq.respectTransparency false in
/-- The structure section comparison is an isomorphism on every compact
quasi-separated open under flat base change of affine bases. -/
theorem isIso_structureSectionsBaseChangeApp_of_isQuasiSeparated
    [IsAffine S] [IsAffine T] [Flat f] (U : X.Opens) (hUc : IsCompact (U : Set X))
    (hUq : IsQuasiSeparated (U : Set X)) :
    IsIso (structureSectionsBaseChangeApp H U) := by
  apply isIso_pushoutOpenComparison_of_isPushout
  have h : g ⁻¹ᵁ U = g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ (⊤ : T.Opens) := by simp
  have hP := (isIso_pushoutSection_iff H (by simp : (⊤ : T.Opens) ≤ f ⁻¹ᵁ ⊤)
    (by simp : U ≤ iX ⁻¹ᵁ ⊤) h).mp
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (by simp) (by simp) h
        (isAffineOpen_top S) (isAffineOpen_top T) hUc hUq)
  have hf : f.appLE ⊤ ⊤ (by simp) = f.appTop := by simp [Scheme.Hom.appLE]
  simp only [Scheme.Hom.appLE_eq_app, hf] at hP
  exact hP.flip

set_option backward.isDefEq.respectTransparency false in
/-- A flat affine base change gives an isomorphism on the entire structure
section presheaf of a Noetherian scheme. -/
def structureSectionsBaseChangeIso_of_noetherian [IsAffine S] [IsAffine T] [Flat f]
    [NoetherianSpace X] :
    structureSectionsOver iX ⋙ ModuleCat.extendScalars f.appTop.hom ≅
      (Opens.map g.base).op ⋙ structureSectionsOver iY := by
  have : IsIso (structureSectionsBaseChange H) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun U ↦
      isIso_structureSectionsBaseChangeApp_of_isQuasiSeparated H U.unop
        (NoetherianSpace.isCompact _) (isQuasiSeparated_univ.of_subset (Set.subset_univ _))
  exact asIso (structureSectionsBaseChange H)

include H in
set_option backward.isDefEq.respectTransparency false in
/-- If the structure unit is an isomorphism on global sections, it remains
one after flat affine base change of a quasi-compact quasi-separated
scheme. -/
theorem isIso_appTop_of_flat_baseChange [IsAffine S] [IsAffine T] [Flat f]
    [CompactSpace X] [QuasiSeparatedSpace X] [IsIso iX.appTop] :
    IsIso iY.appTop := by
  have h : (⊤ : Y.Opens) = g ⁻¹ᵁ (⊤ : X.Opens) ⊓ iY ⁻¹ᵁ (⊤ : T.Opens) := by simp
  have hP := (isIso_pushoutSection_iff H (by simp : (⊤ : T.Opens) ≤ f ⁻¹ᵁ ⊤)
    (by simp : (⊤ : X.Opens) ≤ iX ⁻¹ᵁ ⊤) h).mp
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (by simp) (by simp) h
        (isAffineOpen_top S) (isAffineOpen_top T) isCompact_univ isQuasiSeparated_univ)
  have hX : iX.appLE ⊤ ⊤ (by simp) = iX.appTop := by simp [Scheme.Hom.appLE]
  have hY : iY.appLE ⊤ ⊤ (by simp) = iY.appTop := by simp [Scheme.Hom.appLE]
  simp only [hX, hY] at hP
  exact hP.isIso_inr_of_isIso

end QtSelection.Geometry.Cohomology
