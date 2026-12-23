import QtSelection.Geometry.Canonical.RelativeExteriorCotangentPullback
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Germs of exterior forms in the cotangent module of the local ring
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [CommRing K] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of K)) (x : X)

local notation "S" => X.presheaf.stalk x
local notation "A" => affineBaseSections K f
local notation "D" => relativeCotangentPresheaf K f

/-- The ground-ring map on the actual scheme stalk. -/
def affineBaseStalkRingHom : CommRingCat.of K ⟶ S :=
  (A).app (op ⊤) ≫ X.presheaf.Γgerm x

/-- The ground-ring map agrees with taking the germ from any open neighborhood. -/
theorem affineBaseStalkRingHom_eq_comp_germ (U : X.Opens) (hx : x ∈ U) :
    affineBaseStalkRingHom K f x = (A).app (op U) ≫ X.presheaf.germ U x hx := by
  let i : U ⟶ ⊤ := homOfLE le_top
  have h := (A).naturality i.op
  change 𝟙 _ ≫ (A).app (op U) = (A).app (op ⊤) ≫ X.presheaf.map i.op at h
  rw [Category.id_comp] at h
  have hg : X.presheaf.map i.op ≫ X.presheaf.germ U x hx = X.presheaf.Γgerm x :=
    X.presheaf.map_germ_eq_Γgerm x hx
  calc
    _ = (A).app (op ⊤) ≫ (X.presheaf.map i.op ≫ X.presheaf.germ U x hx) :=
      congrArg ((A).app (op ⊤) ≫ ·) hg.symm
    _ = ((A).app (op ⊤) ≫ X.presheaf.map i.op) ≫ X.presheaf.germ U x hx :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ X.presheaf.germ U x hx) h.symm

/-- The ground-ring algebra on the native scheme stalk. -/
abbrev affineBaseStalkAlgebra : Algebra K S := (affineBaseStalkRingHom K f x).hom.toAlgebra

/-- The actual section algebra and its germ form the native ground-ring tower. -/
theorem isScalarTower_affineBaseSections_stalk (U : X.Opens) (hx : x ∈ U) :
    letI : Algebra K Γ(X, U) := ((A).app (op U)).hom.toAlgebra
    letI : Algebra K S := affineBaseStalkAlgebra K f x
    letI : Algebra Γ(X, U) S := (X.presheaf.germ U x hx).hom.toAlgebra
    IsScalarTower K Γ(X, U) S := by
  let R := Γ(X, U)
  let _ : Algebra K R := ((A).app (op U)).hom.toAlgebra
  let _ : Algebra K S := affineBaseStalkAlgebra K f x
  let _ : Algebra R S := (X.presheaf.germ U x hx).hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (affineBaseStalkRingHom_eq_comp_germ K f x U hx))

/-- The stalk homomorphism of a scheme morphism preserves the ground-ring map. -/
theorem affineBaseStalkRingHom_comp_stalkMap {Y : Scheme.{u}} (j : Y ⟶ X) (y : Y) :
    affineBaseStalkRingHom K f (j y) ≫ j.stalkMap y = affineBaseStalkRingHom K (j ≫ f) y := by
  let U : X.Opens := ⊤
  let h : j y ∈ U := trivial
  calc
    _ = ((A).app (op U) ≫ X.presheaf.germ U (j y) h) ≫ j.stalkMap y :=
      congrArg (· ≫ j.stalkMap y) (affineBaseStalkRingHom_eq_comp_germ K f (j y) U h)
    _ = (A).app (op U) ≫ (X.presheaf.germ U (j y) h ≫ j.stalkMap y) := Category.assoc _ _ _
    _ = (A).app (op U) ≫ (j.app U ≫ Y.presheaf.germ (j ⁻¹ᵁ U) y h) :=
      congrArg ((A).app (op U) ≫ ·) (j.germ_stalkMap U y h)
    _ = ((A).app (op U) ≫ j.app U) ≫ Y.presheaf.germ (j ⁻¹ᵁ U) y h := (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ Y.presheaf.germ (j ⁻¹ᵁ U) y h)
      (affineBaseSections_comp_schemeApp K j f U).symm).trans
        (affineBaseStalkRingHom_eq_comp_germ K (j ≫ f) y (j ⁻¹ᵁ U) h).symm

local notation "DS" => CommRingCat.KaehlerDifferential (affineBaseStalkRingHom K f x)

/-- The universal differential map on sections sends a differential to the
corresponding differential of the section's germ. -/
def relativeCotangentStalkGerm (U : X.Opens) (hx : x ∈ U) :
    (D).obj (op U) ⟶ (ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).obj (DS) :=
  CommRingCat.KaehlerDifferential.map (g := 𝟙 (CommRingCat.of K))
    (g' := X.presheaf.germ U x hx)
    ((Category.id_comp _).trans (affineBaseStalkRingHom_eq_comp_germ K f x U hx))

theorem relativeCotangentStalkGerm_d (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    relativeCotangentStalkGerm K f x U hx
        (CommRingCat.KaehlerDifferential.d (f := (A).app (op U)) a) =
      CommRingCat.KaehlerDifferential.d (f := affineBaseStalkRingHom K f x)
        (X.presheaf.germ U x hx a) :=
  CommRingCat.KaehlerDifferential.map_d (g := 𝟙 (CommRingCat.of K)) (g' := X.presheaf.germ U x hx)
    ((Category.id_comp _).trans (affineBaseStalkRingHom_eq_comp_germ K f x U hx)) a

private def germScalarComp {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) (N : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars (X.presheaf.germ V x (i.le hx)).hom).obj N ≅
      (ModuleCat.restrictScalars (X.presheaf.map i.op).hom).obj
        ((ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).obj N) :=
  ModuleCat.restrictScalarsComp'App _ _ _ (congrArg CommRingCat.Hom.hom
    (X.presheaf.germ_res i x hx).symm) N

private theorem germScalarComp_inv_apply {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U)
    (N : ModuleCat.{u} S) (z : N) : (germScalarComp x i hx N).inv z = z := rfl

/-- The cotangent germ agrees before and after restricting to a smaller neighborhood. -/
theorem relativeCotangentStalkGerm_restrict {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U)
    (z : (D).obj (op V)) :
    relativeCotangentStalkGerm K f x U hx ((D).map i.op z) =
      relativeCotangentStalkGerm K f x V (i.le hx) z := by
  let r := X.presheaf.map i.op
  let a := relativeCotangentStalkGerm K f x U hx
  let b := relativeCotangentStalkGerm K f x V (i.le hx)
  let c := germScalarComp x i hx (DS)
  have he : (D).map i.op ≫ (ModuleCat.restrictScalars r.hom).map a ≫ c.inv = b := by
    apply CommRingCat.KaehlerDifferential.ext
    intro t
    change c.inv (a ((D).map i.op (CommRingCat.KaehlerDifferential.d t))) = b _
    have hd := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d (A) i.op t
    exact (germScalarComp_inv_apply x i hx (DS) _).trans <|
      (congrArg (fun w : (D).obj (op U) ↦ a w) hd).trans <|
      (relativeCotangentStalkGerm_d K f x U hx (r t)).trans <|
      (congrArg (CommRingCat.KaehlerDifferential.d (f := affineBaseStalkRingHom K f x))
        (X.presheaf.germ_res_apply i x hx t)).trans (relativeCotangentStalkGerm_d K f x V (i.le hx) t).symm
  have he' := congr($(he) z)
  change c.inv (a ((D).map i.op z)) = b z at he'
  exact (germScalarComp_inv_apply x i hx (DS) _).symm.trans he'

variable (n : ℕ)
local notation "E" => relativeExteriorCotangentPresheaf K f n
local notation "ES" => (DS).exteriorPower n

/-- Exterior differential forms map to the exterior cotangent module of the actual local ring. -/
def relativeExteriorCotangentStalkGerm (U : X.Opens) (hx : x ∈ U) :
    (E).obj (op U) ⟶ (ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).obj (ES) :=
  exteriorModuleRestrict (X.presheaf.germ U x hx) (relativeCotangentStalkGerm K f x U hx) n

/-- The same cotangent germ as a semilinear map over the ring germ. -/
def relativeExteriorCotangentStalkGermSemilinear (U : X.Opens) (hx : x ∈ U) :
    (E).obj (op U) →ₛₗ[(X.presheaf.germ U x hx).hom] (ES) where
  __ := (relativeExteriorCotangentStalkGerm K f x n U hx).hom.toAddMonoidHom
  map_smul' := (relativeExteriorCotangentStalkGerm K f x n U hx).hom.map_smul

/-- Exterior cotangent germs on neighborhoods form a cocone. -/
theorem relativeExteriorCotangentStalkGerm_restrict {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U)
    (z : (E).obj (op V)) :
    relativeExteriorCotangentStalkGerm K f x n U hx ((E).map i.op z) =
      relativeExteriorCotangentStalkGerm K f x n V (i.le hx) z := by
  let r := X.presheaf.map i.op
  let a := relativeExteriorCotangentStalkGerm K f x n U hx
  let b := relativeExteriorCotangentStalkGerm K f x n V (i.le hx)
  let c := germScalarComp x i hx (ES)
  have he : (E).map i.op ≫ (ModuleCat.restrictScalars r.hom).map a ≫ c.inv = b := by
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext (R := Γ(X, V))
    apply AlternatingMap.ext
    intro v
    let w := ModuleCat.exteriorPower.mk (R := Γ(X, V)) (M := (D).obj (op V)) v
    change c.inv (a (exteriorModuleRestrict r ((D).map i.op) n w)) = b w
    refine (germScalarComp_inv_apply x i hx (ES) _).trans ?_
    change exteriorModuleRestrict (X.presheaf.germ U x hx) (relativeCotangentStalkGerm K f x U hx) n
        (exteriorModuleRestrict r ((D).map i.op) n w) =
      exteriorModuleRestrict (X.presheaf.germ V x (i.le hx))
        (relativeCotangentStalkGerm K f x V (i.le hx)) n w
    rw [show w = ModuleCat.exteriorPower.mk (R := Γ(X, V)) (M := (D).obj (op V)) v from rfl,
      exteriorModuleRestrict_mk, exteriorModuleRestrict_mk, exteriorModuleRestrict_mk]
    exact congrArg (fun w : Fin n → DS ↦ (ModuleCat.exteriorPower.mk w : ES))
      (funext fun j ↦ relativeCotangentStalkGerm_restrict K f x i hx (v j))
  have he' := congr($(he) z)
  change c.inv (a ((E).map i.op z)) = b z at he'
  exact (germScalarComp_inv_apply x i hx (ES) _).symm.trans he'

/-- On affine opens the native cotangent germ is localization at the
corresponding prime. -/
theorem relativeExteriorCotangentStalkGerm_isLocalizedModule {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x ∈ U) :
    IsLocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (relativeExteriorCotangentStalkGerm K f x n U hx).hom := by
  let R := Γ(X, U)
  let g := X.presheaf.germ U x hx
  let M := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  let _ : Algebra K R := ((A).app (op U)).hom.toAlgebra
  let _ : Algebra K S := affineBaseStalkAlgebra K f x
  let _ : Algebra R S := g.hom.toAlgebra
  let _ : IsLocalization M S := hU.isLocalization_stalk ⟨x, hx⟩
  let _ : IsScalarTower K R S := isScalarTower_affineBaseSections_stalk K f x U hx
  have hd : IsLocalizedModule M (relativeCotangentStalkGerm K f x U hx).hom :=
    KaehlerDifferential.isLocalizedModule_map K R S M
  exact exteriorModuleRestrict_isLocalizedModule g (relativeCotangentStalkGerm K f x U hx)
    M n inferInstance hd

end QtSelection.Geometry.Canonical
