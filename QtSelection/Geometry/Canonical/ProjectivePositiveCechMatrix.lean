import QtSelection.Geometry.Canonical.ProjectivePositiveTwistSheafMatrices
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistCechBiproduct

/-!
# Degree-zero Čech cohomology of complementary twist matrices

The transposed polynomial entries of the complementary positive twists
act on their native Čech classes by ordinary homogeneous multiplication.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules HomologicalComplex
open QtSelection.Geometry.Cohomology QtSelection.Geometry.Canonical.ProjectiveCech
open QtSelection.Geometry.Cohomology.IncreasingCech

universe u

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero identification of ordered Čech cohomology with global sections is natural. -/
private theorem orderedCechZeroSectionsIso_naturality {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (U : X.OrderedAffineCover) {M L : X.Modules} (g : M ⟶ L) :
    (orderedSchemeCechIntFunctor f U.U ⋙ homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g ≫
        (orderedSchemeCechIntHomologyIso f U.U L 0 ≪≫ coordinateHomologyZeroGlobalSectionsIso f L U).hom =
      (orderedSchemeCechIntHomologyIso f U.U M 0 ≪≫ coordinateHomologyZeroGlobalSectionsIso f M U).hom ≫
        (schemeLinearSections f ⊤).map g := by
  let H := orderedSchemeCechFunctor f U.U ⋙ homologyFunctor (ModuleCat.{u} R) (.up ℕ) 0
  let E (M : X.Modules) := orderedSchemeCechIntHomologyIso f U.U M 0
  let C (M : X.Modules) := coordinateHomologyZeroGlobalSectionsIso f M U
  have hCinv : (schemeLinearSections f ⊤).map g ≫ (C L).inv = (C M).inv ≫ H.map g :=
    coordinateHomologyZeroGlobalSectionsIso_inv_naturality f M U ((schemeModuleSectionFunctor f).map g)
  have hC : H.map g ≫ (C L).hom = (C M).hom ≫ (schemeLinearSections f ⊤).map g :=
    (CommSq.vert_inv (g := (C M).symm) (h := (C L).symm) ⟨hCinv⟩).w
  exact ((CommSq.mk (orderedSchemeCechIntHomologyIso_naturality f U g 0)).vert_comp (CommSq.mk hC)).w

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin K) R
local notation "P" => projectiveSpace R (m + 1)
local notation "Cover" => stdCoverPullback (𝟙 P)
local notation "S" => (𝟙 P) ≫ projectiveSpaceToSpec R N
local notation "Pos" => positiveTwistingSheaf R N
local notation "Global" => fun d => sectionModuleOverBase (S) (Pos d) ⊤
local notation "F" => projectiveOrderedCechIntHomologyFunctor R m 0

private theorem positivePolynomial_app_eq_matrixGlobal (d e : ℕ) (p : 𝒜 e) (s : Γ(Pos d, ⊤)) :
    (positiveTwistMultiplication R N d e p).app ⊤ s =
      projectiveTwistMatrixEntryGlobal R m (rfl : K + (d + e) = K + (d + e)) (rfl : K + d = K + d)
        (.polynomial e (Nat.add_assoc K d e).symm p) s := by
  have hEntry : ∀ a (h : a = (K + d) + e),
      (actualPositiveTwistGlobalSectionsEquiv R m (d + e)
        (projectiveTwistMatrixEntryGlobal R m (h.trans (Nat.add_assoc K d e))
          (rfl : K + d = K + d) (.polynomial e h p) s)).val =
         p.val * (actualPositiveTwistGlobalSectionsEquiv R m d s).val := by
    intro a h
    subst a
    exact projectiveTwistMatrixEntryGlobal_apply_polynomial R m (Nat.add_assoc K d e) rfl p s
  apply (actualPositiveTwistGlobalSectionsEquiv R m (d + e)).injective
  apply Subtype.ext
  calc
    _ = (twistHomogeneousProduct R N (actualPositiveTwistGlobalSectionsEquiv R m d s) p).val :=
      congrArg Subtype.val (actualPositiveTwistGlobalSectionsEquiv_multiplication R m d e p s)
    _ = p.val * (actualPositiveTwistGlobalSectionsEquiv R m d s).val := mul_comm _ _
    _ = _ := (hEntry (K + (d + e)) (Nat.add_assoc K d e).symm).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual global section map of a complementary positive matrix entry. -/
theorem projectiveTwistMatrixEntryPositiveSheaf_app {a b c d : ℕ} (ha : a = K + c) (hb : b = K + d)
    (p : ProjectiveTwistMatrixEntry R m a b) (s : (Global) d) :
    (projectiveTwistMatrixEntryPositiveSheaf R m ha hb p).app ⊤ s =
      projectiveTwistMatrixEntryGlobal R m ha hb p s := by
  subst a
  subst b
  cases p with
  | zero => simp [projectiveTwistMatrixEntryPositiveSheaf, projectiveTwistMatrixEntryGlobal]
  | polynomial e h p =>
    have hcd : c = d + e := Nat.add_left_cancel (h.trans (Nat.add_assoc K d e))
    subst c
    change ((positiveTwistMultiplication R N d e p) ≫ 𝟙 (Pos (d + e))).app ⊤ s = _
    rw [Category.comp_id]
    exact positivePolynomial_app_eq_matrixGlobal R m d e p s

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The native degree-zero Čech identification with global sections is natural. -/
theorem projectivePositiveCechIntHomologyZeroIso_naturality {d e : ℕ} (g : Pos d ⟶ Pos e) :
    (F).map g ≫ (projectivePositiveCechIntHomologyZeroIso R m e).hom =
      (projectivePositiveCechIntHomologyZeroIso R m d).hom ≫ (schemeLinearSections (S) ⊤).map g :=
  orderedCechZeroSectionsIso_naturality (S) (Cover) g

variable {I J : Type} [Fintype I] [Fintype J]

set_option backward.isDefEq.respectTransparency false in
/-- Native degree-zero Čech cohomology takes the complementary positive sheaf
matrix to the transposed homogeneous matrix on global sections. -/
theorem projectivePositiveCechIntBiproductZeroIso_matrix (a c : I → ℕ) (b d : J → ℕ)
    (ha : ∀ i, a i = K + c i) (hb : ∀ j, b j = K + d j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j))
    (x : (F).obj (finiteSheafBiproduct (Pos ∘ d))) :
    (projectivePositiveCechIntBiproductZeroIso R m c).hom
        ((F).map (projectivePositiveTwistSheafMatrixMap R m a c b d ha hb p) x) =
      projectiveTwistMatrixGlobal R m ha hb p ((projectivePositiveCechIntBiproductZeroIso R m d).hom x) := by
  funext i
  rw [projectiveTwistMatrixGlobal, QtSelection.finiteDependentMatrixMap_apply]
  let z := (finiteSheafBiproductFunctorIso (F) (Pos ∘ d)).hom x
  let C (e : ℕ) := (projectivePositiveCechIntHomologyZeroIso R m e).hom
  let g := fun i j => projectiveTwistMatrixEntryPositiveSheaf R m (ha i) (hb j) (p j i)
  change (C (c i)) ((finiteSheafBiproductFunctorIso (F) (Pos ∘ c)).hom
    ((F).map (finiteSheafMatrixMap (Pos ∘ d) (Pos ∘ c) g) x) i) =
    ∑ j, projectiveTwistMatrixEntryGlobal R m (ha i) (hb j) (p j i) (C (d j) (z j))
  rw [finiteSheafBiproductFunctorIso_matrix_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn := projectivePositiveCechIntHomologyZeroIso_naturality R m (g i j)
  exact (congrArg (fun h : (F).obj (Pos (d j)) ⟶ ModuleCat.of R ((Global) (c i)) => h (z j)) hn).trans
    (projectiveTwistMatrixEntryPositiveSheaf_app R m (ha i) (hb j) (p j i) (C (d j) (z j)))

end QtSelection.Geometry.Canonical.ProjectiveSpace
