import QtSelection.Geometry.Canonical.ProjectivePositiveGlobalRatios
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMultiplicationLaws

/-!
# Homogeneous multiplication on positive projective twists

The coordinate ratios of a homogeneous polynomial act on the actual positive
twisting sheaves. On global sections this action is homogeneous multiplication.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (n d e : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "U" => twistingCover R n
local notation "C" => positiveTwistingCocycle R n
local notation "t" => twistingCocycle R n
local notation "Pos" => positiveTwistingSheaf R n

private theorem positiveTwistMultiplier_transition
    (p : 𝒜 e) (i j : ULift.{u} (Fin (n + 1))) {W : (P).Opens}
    (h : W ≤ U i ⊓ U j) :
    rO (h.trans inf_le_left) (homogeneousRatioSection R n e p i.down) * rO h ((C d).u i j) =
      rO h ((C (d + e)).u i j) * rO (h.trans inf_le_right) (homogeneousRatioSection R n e p j.down) := by
  let a := rO h ((t).u i j)
  let z := rO (h.trans inf_le_right) (homogeneousRatioSection R n e p j.down)
  have hp : rO (h.trans inf_le_left) (homogeneousRatioSection R n e p i.down) = a ^ e * z := by
    change _ = rO h (rO inf_le_left (coordinateRatioSection R n i.down j.down)) ^ e * z
    rw [rO_rO]
    exact homogeneousRatioSection_transition R n e p i.down j.down _ _
  rw [hp]
  change a ^ e * z * rO h (((t).u i j) ^ d) = rO h (((t).u i j) ^ (d + e)) * z
  rw [map_pow, map_pow]
  change a ^ e * z * a ^ d = a ^ (d + e) * z
  rw [pow_add]
  ring

/-- Multiplication by the homogeneous polynomial on sections of positive twists. -/
def positiveTwistMultiplicationSections (p : 𝒜 e) (T : (P).Opens) :
    Γ(glueOfCocycle (C d), T) →+ Γ(glueOfCocycle (C (d + e)), T) where
  toFun s := glueMk (C (d + e)) T (fun i =>
    rO inf_le_right (homogeneousRatioSection R n e p i.down) * glueComponent (C d) T i s) <| by
      intro i j
      simp only [map_mul, rO_rO]
      rw [glueComponent_transition (C d) T i j s]
      let W := T ⊓ (U i ⊓ U j)
      let h : W ≤ U i ⊓ U j := inf_le_right
      have hp := positiveTwistMultiplier_transition R n d e p i j h
      calc
        _ = (rO (h.trans inf_le_left) (homogeneousRatioSection R n e p i.down) *
            rO h ((C d).u i j)) * rO (leTj T i j) (glueComponent (C d) T j s) :=
          (mul_assoc _ _ _).symm
        _ = _ := by rw [hp, mul_assoc]
  map_zero' := by
    apply glue_ext (C (d + e))
    intro i
    rw [glueComponent_glueMk, map_zero, mul_zero, map_zero]
  map_add' s₁ s₂ := by
    apply glue_ext (C (d + e))
    intro i
    change glueComponent (C (d + e)) T i (glueMk (C (d + e)) T _ _) =
      glueComponent (C (d + e)) T i (glueMk (C (d + e)) T _ _ + glueMk (C (d + e)) T _ _)
    simp only [glueComponent_glueMk, map_add, mul_add]

private theorem positiveTwistMultiplicationSections_restrict (p : 𝒜 e)
    {T S : (P).Opens} (h : S ≤ T) (x : Γ(glueOfCocycle (C d), T)) :
    positiveTwistMultiplicationSections R n d e p S
        ((glueOfCocycle (C d)).presheaf.map (homOfLE h).op x) =
      (glueOfCocycle (C (d + e))).presheaf.map (homOfLE h).op
        (positiveTwistMultiplicationSections R n d e p T x) := by
  apply glue_ext (C (d + e))
  intro i
  dsimp only [positiveTwistMultiplicationSections, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [glueComponent_glueMk, glueComponent_map, glueComponent_map, glueComponent_glueMk, map_mul, rO_rO]

private theorem positiveTwistMultiplicationSections_smul (p : 𝒜 e)
    (T : (P).Opens) (r : Γ(P, T)) (s : Γ(glueOfCocycle (C d), T)) :
    positiveTwistMultiplicationSections R n d e p T (r • s) =
      r • positiveTwistMultiplicationSections R n d e p T s := by
  apply glue_ext (C (d + e))
  intro i
  dsimp only [positiveTwistMultiplicationSections, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [glueComponent_glueMk, glueComponent_smul, glueComponent_smul, glueComponent_glueMk]
  ring

/-- The actual morphism of positive twists induced by a homogeneous polynomial. -/
def positiveTwistMultiplication (p : 𝒜 e) : Pos d ⟶ Pos (d + e) :=
  ⟨PresheafOfModules.homMk
    { app := fun T => AddCommGrpCat.ofHom (positiveTwistMultiplicationSections R n d e p T.unop)
      naturality := by
        intro T S f
        ext x
        exact positiveTwistMultiplicationSections_restrict R n d e p (leOfHom f.unop) x }
    (fun T r s => positiveTwistMultiplicationSections_smul R n d e p T.unop r s)⟩

/-- The coordinate component of positive twisting multiplication is the
original chart ratio times the source component. -/
theorem positiveTwistMultiplication_glueComponent (p : 𝒜 e) (T : (P).Opens)
    (x : Γ(Pos d, T)) (i : ULift.{u} (Fin (n + 1))) :
    glueComponent (C (d + e)) T i ((positiveTwistMultiplication R n d e p).app T x) =
      rO inf_le_right (homogeneousRatioSection R n e p i.down) * glueComponent (C d) T i x := rfl

/-- On positive global sections, the actual sheaf morphism acts by the product
of the homogeneous polynomials. -/
theorem actualPositiveTwistGlobalSectionsEquiv_multiplication
    (R : Type u) [CommRing R] (m d e : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R e)
    (s : Γ(positiveTwistingSheaf R (m + 1) d, ⊤)) :
    actualPositiveTwistGlobalSectionsEquiv R m (d + e)
        ((positiveTwistMultiplication R (m + 1) d e p).app ⊤ s) =
      twistHomogeneousProduct R (m + 1) (actualPositiveTwistGlobalSectionsEquiv R m d s) p := by
  let i : ULift.{u} (Fin (m + 1 + 1)) := ULift.up 0
  let h : ⊤ ⊓ twistingCover R (m + 1) i ≤ twistingCover R (m + 1) i := inf_le_right
  let s' := (positiveTwistMultiplication R (m + 1) d e p).app ⊤ s
  let q := actualPositiveTwistGlobalSectionsEquiv R m d s
  apply homogeneousRatioSection_injective R (m + 1) (d + e) i.down
  apply (rO_bijective_of_le_le h (le_inf le_top le_rfl)).injective
  change rO h (homogeneousRatioSection R (m + 1) (d + e)
      (actualPositiveTwistGlobalSectionsEquiv R m (d + e) s') i.down) =
    rO h (homogeneousRatioSection R (m + 1) (d + e) (twistHomogeneousProduct R (m + 1) q p) i.down)
  calc
    _ = glueComponent (positiveTwistingCocycle R (m + 1) (d + e)) ⊤ i s' :=
      (actualPositiveTwistGlobalSectionsEquiv_glueComponent R m (d + e) s' i).symm
    _ = rO h (homogeneousRatioSection R (m + 1) e p i.down) *
          glueComponent (positiveTwistingCocycle R (m + 1) d) ⊤ i s :=
      positiveTwistMultiplication_glueComponent R (m + 1) d e p ⊤ s i
    _ = rO h (homogeneousRatioSection R (m + 1) e p i.down) *
          rO h (homogeneousRatioSection R (m + 1) d q i.down) :=
      congrArg (_ * ·) (actualPositiveTwistGlobalSectionsEquiv_glueComponent R m d s i)
    _ = _ := by rw [homogeneousRatioSection_product, map_mul, mul_comm]

end QtSelection.Geometry.Canonical.ProjectiveSpace
