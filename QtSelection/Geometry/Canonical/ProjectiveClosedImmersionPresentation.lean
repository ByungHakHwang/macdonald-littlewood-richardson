import QtSelection.Geometry.Canonical.ProjectiveClosedImmersionQuotient
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Native homogeneous presentation of a projective closed immersion

The embedded closed scheme is isomorphic over the ambient projective
scheme to the projective spectrum of its homogeneous coordinate quotient.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
open QtSelection.Algebra

namespace QtSelection.Geometry.Canonical

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

set_option quotPrecheck false
set_option hygiene false
local notation "J₀" => closedImmersionHomogeneousIdeal i
local notation "ιy" => homogeneousQuotientProjι J₀
set_option hygiene true

variable {Y : Scheme.{u}} (i : Y ⟶ projectiveSpace R n) [IsClosedImmersion i]

private def coordinateChartProduct (j : Fin (n + 1)) : P :=
  ∏ k ∈ ({j} : Finset (Fin (n + 1))), X k

private theorem coordinateChartProduct_mem (j : Fin (n + 1)) :
    coordinateChartProduct (R := R) j ∈ 𝒜 (({j} : Finset (Fin (n + 1))).card) :=
  prodX_mem {j}

private def coordinateAffineOpen (j : Fin (n + 1)) : (projectiveSpace R n).affineOpens :=
  ⟨Proj.basicOpen 𝒜 (coordinateChartProduct j),
    Proj.isAffineOpen_basicOpen _ _ (coordinateChartProduct_mem j) (by simp)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem closedImmersionHomogeneousIdeal_kerChart (j : Fin (n + 1)) :
    i.ker.ideal (coordinateAffineOpen j) = (ιy).ker.ideal (coordinateAffineOpen j) := by
  let T : Finset (Fin (n + 1)) := {j}
  let s := coordinateChartProduct (R := R) j
  have hs : s ∈ 𝒜 T.card := coordinateChartProduct_mem j
  have hd : 0 < T.card := by simp [T]
  let U := coordinateAffineOpen (R := R) j
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  apply Ideal.ext
  intro x
  let e := Proj.basicOpenIsoAway 𝒜 s hs hd
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective x
  have hker := homogeneousQuotientProj_kerChart J₀ hs hd
  have hmem : e.hom z ∈ RingHom.ker ((ιy).app U.val).hom ↔
      z ∈ homogeneousQuotientChartIdeal J₀ s := by
    rw [← hker]
    rfl
  rw [hmem]
  change i.app U.val (e.hom z) = 0 ↔ _
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs z
  rw [mk_mem_homogeneousQuotientChartIdeal_iff J₀ hs m a ha]
  exact testAtI_singleton_zero_iff i j m (show a ∈ 𝒜 (m * T.card) from by
    simpa only [nsmul_eq_mul, Nat.cast_id] using ha)

set_option backward.isDefEq.respectTransparency false in
/-- The recovered homogeneous quotient and the original closed immersion
determine the same closed-subscheme ideal sheaf. -/
theorem ker_closedImmersionHomogeneousQuotient :
    i.ker = (ιy).ker := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (coordinateAffineOpen (R := R))
  · have hcover := Proj.iSup_basicOpen_eq_top 𝒜
      (MvPolynomial.X : Fin (n + 1) → P) (ProjSpace.irrelevant_le_span_X R n)
    simpa only [coordinateAffineOpen, coordinateChartProduct, Finset.prod_singleton] using hcover
  · exact closedImmersionHomogeneousIdeal_kerChart i

/-- The closed subscheme is the Proj of the actual homogeneous coordinate
quotient, with its original ambient map. -/
def closedImmersionIsoHomogeneousQuotientProj :
    Y ≅ Proj (homogeneousQuotientComponent J₀) :=
  asIso i.toImage ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.subscheme (ker_closedImmersionHomogeneousQuotient i)) ≪≫
      (asIso (ιy).toImage).symm

private theorem eqToIso_subscheme_hom_comp_ι {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι =
      I.subschemeι := by
  subst J
  simp

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem closedImmersionIsoHomogeneousQuotientProj_hom_comp :
    (closedImmersionIsoHomogeneousQuotientProj i).hom ≫ ιy = i := by
  let g := ιy
  let e := asIso g.toImage
  have he : e.inv ≫ g = g.imageι := by
    calc
      e.inv ≫ g = e.inv ≫ (e.hom ≫ g.imageι) :=
        congrArg (e.inv ≫ ·) g.toImage_imageι.symm
      _ = g.imageι := e.inv_hom_id_assoc _
  change (i.toImage ≫ (eqToIso (congrArg Scheme.IdealSheafData.subscheme
    (ker_closedImmersionHomogeneousQuotient i))).hom ≫ e.inv) ≫ g = i
  rw [Category.assoc, Category.assoc, he,
    eqToIso_subscheme_hom_comp_ι (ker_closedImmersionHomogeneousQuotient i)]
  exact i.toImage_imageι

set_option backward.isDefEq.respectTransparency false in
/-- For isomorphic schemes over `X`, the sheaf quotient of one closed immersion is the direct image
of the structure sheaf of the other scheme. -/
private def structureQuotientSheafIsoOfIso {X Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ X}
    [IsClosedImmersion g] (e : Y ≅ Z) (h : e.hom ≫ g = f) :
    closedImmersionStructureQuotientSheaf g ≅
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  let β : SheafOfModules.unit Z.ringCatSheaf ⟶
      (Scheme.Modules.pushforward e.hom).obj (SheafOfModules.unit Y.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit e.hom.toRingCatSheafHom
  have : IsIso β := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (e.hom.app V))
  closedImmersionStructureQuotientSheafifyIso g ≪≫
    (Scheme.Modules.pushforward g).mapIso (asIso β) ≪≫
      (Scheme.Modules.pushforwardComp e.hom g).app _ ≪≫
        (Scheme.Modules.pushforwardCongr h).app _

/-- The structure sheaf on an embedded projective closed subscheme, pushed
forward to the ambient projective space, is the sheaf of its homogeneous
coordinate quotient. -/
def closedImmersionHomogeneousQuotientSheafIso :
    homogeneousQuotientProjSheaf J₀ ≅
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  structureQuotientSheafIsoOfIso (closedImmersionIsoHomogeneousQuotientProj i)
    (closedImmersionIsoHomogeneousQuotientProj_hom_comp i)

end QtSelection.Geometry.Canonical
