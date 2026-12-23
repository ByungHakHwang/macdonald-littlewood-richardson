import QtSelection.Geometry.Canonical.FrameCocycleMorphism
import QtSelection.Geometry.Canonical.ProjectiveNegativeAcyclic
import QtSelection.Geometry.Canonical.ProjectivePositiveGlobalRatios
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMultiplicationLaws
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices

/-!
# Morphisms between negative projective twists

Every morphism between two negative twists is a unique homogeneous
polynomial of the degree difference when that difference is nonnegative.
For negative degree difference the morphism is zero. These statements
classify the entries of maps between actual finite twist biproducts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace Scheme.Modules
open Scheme.Modules.GlueOfCocycle
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin K) R
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => twistingCover R N
local notation "C" => negativeTwistingCocycle R N
local notation "D" => positiveTwistingCocycle R N
local notation "T" => twistingCocycle R N
local notation "Twist" => negativeTwistingSheaf R N
local notation "Map" => cocycleMorphismFrameCoefficient
local notation "S" => ((𝟙 P) ≫ projectiveSpaceToSpec R N)

private theorem positiveQuotientCocycle (d e : ℕ) (i j : ULift.{u} (Fin K)) :
    ((D) e).u i j * ((C) (d + e)).u i j = ((C) d).u i j := by
  let a := (T).u i j
  let b := rO (le_of_eq (inf_comm (U i) (U j))) ((T).u j i)
  change a ^ e * b ^ (d + e) = b ^ d
  have h : a * b = 1 := (T).mul_symm i j
  calc
    _ = (a * b) ^ e * b ^ d := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [h, one_pow, one_mul]

private theorem negativeQuotientCocycle (d e : ℕ) (i j : ULift.{u} (Fin K)) :
    ((C) e).u i j * ((C) d).u i j = ((C) (d + e)).u i j := by
  let a := rO (le_of_eq (inf_comm (U i) (U j))) ((T).u j i)
  change a ^ e * a ^ d = a ^ (d + e)
  exact (mul_comm _ _).trans (pow_add a d e).symm

/-- The local frame coefficient of the actual homogeneous polynomial
morphism is its ordinary projective coordinate ratio. -/
theorem negativeTwistMultiplication_frameCoefficient (d e : ℕ) (p : 𝒜 e)
    (i : ULift.{u} (Fin K)) :
    Map ((C) (d + e)) ((C) d) (negativeTwistMultiplication R N d e p) i =
      homogeneousRatioSection R N e p i.down := by
  let h : U i ⊓ U i ≤ U i := inf_le_right
  apply (rO_bijective_of_le_le h (le_inf le_rfl le_rfl)).injective
  let φ := negativeTwistMultiplication R N d e p
  have hφ := congrArg (glueComponent ((C) d) (U i) i)
    (cocycleMorphismFrameCoefficient_smul ((C) (d + e)) ((C) d) φ i)
  rw [glueComponent_smul, glueComponent_glueFrame_self, mul_one] at hφ
  refine hφ.trans ((negativeTwistMultiplication_glueComponent R N d e p (U i)
    (glueFrame ((C) (d + e)) i) i).trans ?_)
  rw [glueComponent_glueFrame_self, mul_one]

/-- The actual morphism given by a homogeneous polynomial determines that polynomial. -/
theorem negativeTwistMultiplication_injective (d e : ℕ) :
    Function.Injective (negativeTwistMultiplication R N d e) := by
  intro p q h
  let i : ULift.{u} (Fin K) := ULift.up 0
  apply homogeneousRatioSection_injective R N e i.down
  have hcoeff := congrArg (fun φ : Twist (d + e) ⟶ Twist d => Map ((C) (d + e)) ((C) d) φ i) h
  rw [negativeTwistMultiplication_frameCoefficient, negativeTwistMultiplication_frameCoefficient] at hcoeff
  exact hcoeff

/-- Every morphism from a negative twist to a strictly more negative twist is zero. -/
theorem negativeTwistHom_zero_of_lt (a b : ℕ) (hab : a < b) (φ : Twist a ⟶ Twist b) : φ = 0 := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hab.le
  subst b
  have he' : 0 < e := by omega
  let z := cocycleMorphismSection ((C) a) ((C) (a + e)) ((C) e) (negativeQuotientCocycle R m a e) φ
  let E := nativeGlobalSectionsCechZeroEquiv (S) (Twist e) (stdCoverPullback (𝟙 P))
  have : Subsingleton ((negativeTwistingSectionPresheaf R N e).H0 (stdCoverPullback (𝟙 P))) :=
    actualNegativeCech_subsingleton_zero R m e he'
  have hz : z = 0 := E.injective (Subsingleton.elim (E z) (E 0))
  apply cocycleMorphism_ext_frameCoefficients ((C) a) ((C) (a + e)) (iSup_twistingCover R N)
  intro i
  refine Eq.trans ?_ (cocycleMorphismFrameCoefficient_zero ((C) a) ((C) (a + e)) i).symm
  let h : ⊤ ⊓ U i ≤ U i := inf_le_right
  apply (rO_bijective_of_le_le h (le_inf le_top le_rfl)).injective
  have hi := cocycleMorphismSection_component ((C) a) ((C) (a + e)) ((C) e)
    (negativeQuotientCocycle R m a e) φ i
  change glueComponent ((C) e) ⊤ i z = rO h _ at hi
  exact hi.symm.trans ((congrArg (glueComponent ((C) e) ⊤ i) hz).trans
    ((map_zero _).trans (map_zero _).symm))

/-- Every morphism of the indicated twists is multiplication by a unique
homogeneous coordinate polynomial. -/
theorem negativeTwistHom_existsUnique_polynomial (d e : ℕ)
    (φ : Twist (d + e) ⟶ Twist d) :
    ∃! p : 𝒜 e, negativeTwistMultiplication R N d e p = φ := by
  let s := cocycleMorphismSection ((C) (d + e)) ((C) d) ((D) e) (positiveQuotientCocycle R m d e) φ
  let p := actualPositiveTwistGlobalSectionsEquiv R m e s
  have hp : negativeTwistMultiplication R N d e p = φ := by
    apply cocycleMorphism_ext_frameCoefficients ((C) (d + e)) ((C) d) (iSup_twistingCover R N)
    intro i
    refine (negativeTwistMultiplication_frameCoefficient R m d e p i).trans ?_
    let h : ⊤ ⊓ U i ≤ U i := inf_le_right
    apply (rO_bijective_of_le_le h (le_inf le_top le_rfl)).injective
    exact (actualPositiveTwistGlobalSectionsEquiv_glueComponent R m e s i).symm.trans (cocycleMorphismSection_component ((C) (d + e)) ((C) d) ((D) e)
      (positiveQuotientCocycle R m d e) φ i)
  exact ⟨p, hp, fun q hq => negativeTwistMultiplication_injective R m d e (hq.trans hp.symm)⟩

/-- Every morphism of two negative twists is represented by a homogeneous
matrix entry, including the zero map in negative degree. -/
theorem projectiveTwistMatrixEntrySheaf_surjective (a b : ℕ) :
    Function.Surjective (projectiveTwistMatrixEntrySheaf R m (a := a) (b := b)) := by
  intro φ
  by_cases hab : b ≤ a
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hab
    subst a
    obtain ⟨p, hp, _⟩ := negativeTwistHom_existsUnique_polynomial R m b e φ
    exact ⟨.polynomial e rfl p, hp⟩
  · exact ⟨.zero, (negativeTwistHom_zero_of_lt R m a b (by omega) φ).symm⟩

section Matrix

universe x y
variable {I : Type x} {J : Type y} [Fintype I] [Fintype J]

/-- A homogeneous matrix represents every morphism between finite biproducts
of the actual negative twists. -/
theorem projectiveTwistSheafMatrixMap_surjective
    (a : I → ℕ) (b : J → ℕ) : Function.Surjective (projectiveTwistSheafMatrixMap R m a b) := by
  intro φ
  let A (i : I) := Twist (a i)
  let B (j : J) := Twist (b j)
  let c (j : J) (i : I) := finiteSheafBiproductι A i ≫ φ ≫ finiteSheafBiproductπ B j
  have h (j : J) (i : I) := projectiveTwistMatrixEntrySheaf_surjective R m (a i) (b j) (c j i)
  choose p hp using h
  refine ⟨p, finiteSheafMatrix_hom_ext A B fun j i => ?_⟩
  exact (finiteSheafMatrixMap_component A B (fun j i => projectiveTwistMatrixEntrySheaf R m (p j i)) j i).trans (hp j i)

end Matrix

end QtSelection.Geometry.Canonical.ProjectiveSpace
