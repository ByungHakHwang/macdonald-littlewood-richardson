import Mathlib.Algebra.Category.ModuleCat.Biproducts
import QtSelection.Geometry.Canonical.ProjectiveLinearDerivedTrace
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMatrixDuality
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices
import QtSelection.Geometry.Cohomology.SchemeOrderedCechHorizontal

/-!
# Čech cohomology of finite sums of projective twists

The base-linear Čech cohomology functor carries the native sheaf
biproduct to the product of the cohomology modules and carries an actual
sheaf matrix to the corresponding matrix between cohomology modules.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open HomologicalComplex QtSelection.Geometry.Cohomology QtSelection.Geometry.Canonical.ProjectiveCech
open Scheme.Modules
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

section Coordinates

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {I J : Type} [Fintype I] [Fintype J]
  (F : X.Modules ⥤ ModuleCat.{u} R) [F.Additive]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates for the image under an additive functor of a finite sheaf biproduct. -/
def finiteSheafBiproductFunctorIso (M : I → X.Modules) :
    F.obj (finiteSheafBiproduct M) ≅ ModuleCat.of R (∀ i, F.obj (M i)) :=
  F.mapBiproduct M ≪≫ ModuleCat.biproductIsoPi (F.obj ∘ M)

set_option backward.isDefEq.respectTransparency false in
theorem finiteSheafBiproductFunctorIso_apply (M : I → X.Modules)
    (x : F.obj (finiteSheafBiproduct M)) (i : I) :
    (finiteSheafBiproductFunctorIso F M).hom x i = F.map (finiteSheafBiproductπ M i) x := by
  let e := ModuleCat.biproductIsoPi (F.obj ∘ M)
  have h : e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) = biproduct.π (F.obj ∘ M) i := by
    rw [← ModuleCat.biproductIsoPi_inv_comp_π, e.hom_inv_id_assoc]
  exact congrArg (fun g : F.obj (finiteSheafBiproduct M) ⟶ F.obj (M i) => g x)
    (show (finiteSheafBiproductFunctorIso F M).hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
      F.map (finiteSheafBiproductπ M i) by
      change (F.mapBiproduct M).hom ≫ e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) = _
      rw [h]
      exact Functor.biproductComparison_π F M i)

set_option backward.isDefEq.respectTransparency false in
/-- An additive functor takes a native sheaf matrix to the matrix of the maps it induces. -/
theorem finiteSheafBiproductFunctorIso_matrix_apply (M : I → X.Modules) (N : J → X.Modules)
    (A : ∀ j i, M i ⟶ N j) (x : F.obj (finiteSheafBiproduct M)) (j : J) :
    (finiteSheafBiproductFunctorIso F N).hom (F.map (finiteSheafMatrixMap M N A) x) j =
      ∑ i, F.map (A j i) ((finiteSheafBiproductFunctorIso F M).hom x i) := by
  rw [finiteSheafBiproductFunctorIso_apply F N _ j]
  have hrs : (∑ i, F.map (A j i) ((finiteSheafBiproductFunctorIso F M).hom x i)) =
      ∑ i, F.map (A j i) (F.map (finiteSheafBiproductπ M i) x) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [finiteSheafBiproductFunctorIso_apply F M x i]
  rw [hrs]
  change (F.map (finiteSheafMatrixMap M N A) ≫ F.map (finiteSheafBiproductπ N j)) x =
    ∑ i, (F.map (finiteSheafBiproductπ M i) ≫ F.map (A j i)) x
  rw [← F.map_comp, finiteSheafMatrixMap_π, biproduct.desc_eq, F.map_sum]
  simp only [F.map_comp, ModuleCat.hom_sum, LinearMap.sum_apply]

set_option backward.isDefEq.respectTransparency false in
theorem finiteSheafBiproductFunctor_isZero (M : I → X.Modules)
    (h : ∀ i, IsZero (F.obj (M i))) : IsZero (F.obj (finiteSheafBiproduct M)) := by
  let _ : ∀ i, Subsingleton (F.obj (M i)) := fun i =>
    ModuleCat.isZero_iff_subsingleton.mp (h i)
  exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
    (finiteSheafBiproductFunctorIso F M)

end Coordinates

section TopClass

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : X.OrderedAffineCover)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the integer-indexed ordered Čech cohomology with the original one is natural. -/
theorem orderedSchemeCechIntHomologyIso_naturality {M L : X.Modules} (φ : M ⟶ L) (q : ℕ) :
    (orderedSchemeCechIntFunctor f U.U ⋙ homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ)
        (q : ℤ)).map φ ≫ (orderedSchemeCechIntHomologyIso f U.U L q).hom =
      (orderedSchemeCechIntHomologyIso f U.U M q).hom ≫
        homologyMap ((orderedSchemeCechFunctor f U.U).map φ) q :=
  extendHomologyIso_hom_naturality ((orderedSchemeCechFunctor f U.U).map φ)
    (ComplexShape.embeddingUpIntGE 0) (by simp [ComplexShape.embeddingUpIntGE])

/-- A positive-degree cohomology module of the integer-indexed ordered Čech complex
in native coordinates. -/
private def cechIntSuccIso [IsSeparated f] (M : X.Modules) (q : ℕ) :
    (orderedSchemeCechIntFunctor f U.U ⋙ homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ)
      ((q + 1 : ℕ) : ℤ)).obj M ≅ ModuleCat.of R ((toOModulePresheaf f M).HSucc U q) :=
  orderedSchemeCechIntHomologyIso f U.U M (q + 1) ≪≫ coordinateHomologyIso (toOModulePresheaf f M) U q

set_option backward.isDefEq.respectTransparency false in
private theorem cechIntSuccIso_naturality [IsSeparated f] {M L : X.Modules} (φ : M ⟶ L)
    (q : ℕ) :
    (orderedSchemeCechIntFunctor f U.U ⋙ homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ)
        ((q + 1 : ℕ) : ℤ)).map φ ≫ (cechIntSuccIso f U L q).hom =
      (cechIntSuccIso f U M q).hom ≫
        ModuleCat.ofHom ((toOModulePresheafHom f φ).toAffHom.HSuccMap U q) := by
  exact ((CommSq.mk (orderedSchemeCechIntHomologyIso_naturality f U φ (q + 1))).vert_comp (CommSq.mk
    (coordinateHomologyIso_naturality U (toOModulePresheafHom f φ) q))).w

end TopClass

section Projective

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "P" => projectiveSpace R (m + 1)
local notation "S" => (𝟙 P) ≫ projectiveSpaceToSpec R N
local notation "Cover" => stdCoverPullback (𝟙 P)
local notation "c" => ComplexShape.up ℤ

/-- The integer-indexed cohomology functor of the native ordered projective Čech complex. -/
abbrev projectiveOrderedCechIntHomologyFunctor (q : ℤ) :=
  orderedSchemeCechIntFunctor S (Cover).U ⋙ homologyFunctor (ModuleCat.{u} R) c q

set_option quotPrecheck false in
local notation:max "Top" t:max => (negativeTwistingSectionPresheaf R (m + 1) t).HSucc (Cover) m

/-- The actual top cohomology class of a negative twist in native Čech coordinates. -/
def projectiveNegativeCechIntTopIso (a : ℕ) :
    (projectiveOrderedCechIntHomologyFunctor R m ((N : ℕ) : ℤ)).obj (negativeTwistingSheaf R N a) ≅
      ModuleCat.of R (Top a) :=
  cechIntSuccIso S (Cover) (negativeTwistingSheaf R N a) m

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The Čech cohomology of each actual negative twist entry is its homogeneous top map. -/
theorem projectiveNegativeCechIntTopIso_matrixEntry {a b : ℕ}
    (p : ProjectiveTwistMatrixEntry R m a b) :
    (projectiveOrderedCechIntHomologyFunctor R m ((N : ℕ) : ℤ)).map
        (projectiveTwistMatrixEntrySheaf R m p) ≫ (projectiveNegativeCechIntTopIso R m b).hom =
      (projectiveNegativeCechIntTopIso R m a).hom ≫ ModuleCat.ofHom
        (projectiveTwistMatrixEntryTop R m p) := by
  cases p with
  | zero =>
    simp [projectiveTwistMatrixEntrySheaf, projectiveTwistMatrixEntryTop]
  | polynomial e h p =>
    subst a
    unfold projectiveNegativeCechIntTopIso
    exact cechIntSuccIso_naturality _ _ _ m

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveOrderedCechIntHomology_isZero_neg (M : (P).Modules) (q : ℤ) (hq : q < 0) :
    IsZero ((projectiveOrderedCechIntHomologyFunctor R m q).obj M) := by
  exact ExactAt.isZero_homology (ExactAt.of_isZero
    (orderedSchemeCechInt_isZero_neg S (Cover).U M q hq))

/-- A strictly negative twist has ordered Čech cohomology only in the top degree. -/
theorem projectiveNegativeCechIntHomology_isZero (a : ℕ) (ha : 0 < a) (q : ℤ)
    (hq : q ≠ ((N : ℕ) : ℤ)) :
    IsZero ((projectiveOrderedCechIntHomologyFunctor R m q).obj (negativeTwistingSheaf R N a)) := by
  by_cases h : q < 0
  · exact projectiveOrderedCechIntHomology_isZero_neg R m _ q h
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  let e := orderedSchemeCechIntHomologyIso S (Cover).U (negativeTwistingSheaf R N a) r
  apply IsZero.of_iso _ e
  cases r with
  | zero => exact negativeTwistingCech_isZero_homology_zero R m a ha
  | succ r => exact negativeTwistingCech_isZero_homology_of_ne_top R m a r (by omega)

/-- A positive twist has ordered Čech cohomology only in degree zero. -/
theorem projectivePositiveCechIntHomology_isZero (e : ℕ) (q : ℤ) (hq : q ≠ 0) :
    IsZero ((projectiveOrderedCechIntHomologyFunctor R m q).obj (positiveTwistingSheaf R N e)) := by
  by_cases h : q < 0
  · exact projectiveOrderedCechIntHomology_isZero_neg R m _ q h
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  let e' := orderedSchemeCechIntHomologyIso S (Cover).U (positiveTwistingSheaf R N e) r
  apply IsZero.of_iso _ e'
  cases r with
  | zero => exact False.elim (hq rfl)
  | succ r => exact positiveTwistingCech_isZero_homology_succ R m e r

/-- The degree-zero Čech class of a positive twist is its actual global section. -/
def projectivePositiveCechIntHomologyZeroIso (e : ℕ) :
    (projectiveOrderedCechIntHomologyFunctor R m 0).obj (positiveTwistingSheaf R N e) ≅
      ModuleCat.of R (sectionModuleOverBase (S) (positiveTwistingSheaf R N e) ⊤) :=
  orderedSchemeCechIntHomologyIso S (Cover).U (positiveTwistingSheaf R N e) 0 ≪≫
    coordinateHomologyZeroGlobalSectionsIso S (positiveTwistingSheaf R N e) (stdCoverPullback (𝟙 P))

variable {I J : Type} [Fintype I] [Fintype J]

/-- Cohomology above or below the top row vanishes for a finite sum of strictly negative twists. -/
theorem projectiveNegativeCechIntBiproduct_isZero (a : I → ℕ) (ha : ∀ i, 0 < a i) (q : ℤ)
    (hq : q ≠ ((N : ℕ) : ℤ)) :
    IsZero ((projectiveOrderedCechIntHomologyFunctor R m q).obj (projectiveTwistSheafBiproduct R m a)) :=
  finiteSheafBiproductFunctor_isZero (projectiveOrderedCechIntHomologyFunctor R m q) _
    fun i => projectiveNegativeCechIntHomology_isZero R m (a i) (ha i) q hq

/-- A finite sum of positive twists has Čech cohomology only in degree zero. -/
theorem projectivePositiveCechIntBiproduct_isZero (e : I → ℕ) (q : ℤ) (hq : q ≠ 0) :
    IsZero ((projectiveOrderedCechIntHomologyFunctor R m q).obj
      (finiteSheafBiproduct fun i => positiveTwistingSheaf R N (e i))) :=
  finiteSheafBiproductFunctor_isZero (projectiveOrderedCechIntHomologyFunctor R m q) _
    fun i => projectivePositiveCechIntHomology_isZero R m (e i) q hq

/-- Native degree-zero coordinates for a finite sum of positive twists. -/
def projectivePositiveCechIntBiproductZeroIso (e : I → ℕ) :
    (projectiveOrderedCechIntHomologyFunctor R m 0).obj
      (finiteSheafBiproduct fun i => positiveTwistingSheaf R N (e i)) ≅
        ModuleCat.of R (∀ i, sectionModuleOverBase (S) (positiveTwistingSheaf R N (e i)) ⊤) :=
  finiteSheafBiproductFunctorIso (projectiveOrderedCechIntHomologyFunctor R m 0) _ ≪≫
    (LinearEquiv.piCongrRight fun i => (projectivePositiveCechIntHomologyZeroIso R m (e i)).toLinearEquiv).toModuleIso

end Projective

end QtSelection.Geometry.Canonical.ProjectiveSpace
