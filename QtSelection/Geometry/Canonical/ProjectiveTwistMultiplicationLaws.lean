import QtSelection.Geometry.Canonical.FrameCocycleGlue
import QtSelection.Geometry.Canonical.ProjectiveNegativeMultiplication
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Polynomial maps of negative twists

The actual maps of twisting sheaves preserve addition and polynomial
multiplication. The twist of degree zero is the structure sheaf.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory HomogeneousLocalization
open Scheme.Modules Scheme.Modules.GlueOfCocycle
open scoped MonoidalCategory

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "Twist" => negativeTwistingSheaf R n
local notation "c" => negativeTwistingCocycle R n
local notation "U" => twistingCover R n

/-- The product of homogeneous polynomials, retaining its degree. -/
def twistHomogeneousProduct {e f : ℕ} (p : 𝒜 e) (q : 𝒜 f) : 𝒜 (e + f) :=
  ⟨p.val * q.val, p.property.mul q.property⟩

theorem homogeneousRatioSection_product {e f : ℕ} (p : 𝒜 e) (q : 𝒜 f) (i : Fin (n + 1)) :
    homogeneousRatioSection R n (e + f) (twistHomogeneousProduct R n p q) i =
      homogeneousRatioSection R n e p i * homogeneousRatioSection R n f q i := by
  unfold homogeneousRatioSection
  rw [← map_mul]
  apply congrArg (Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul]
  simp only [twistHomogeneousProduct, pow_add]
  congr 1

/-- On the coordinate components of a section, polynomial multiplication is
multiplication by the restriction of its homogeneous chart ratio. -/
theorem negativeTwistMultiplication_glueComponent (d e : ℕ) (p : 𝒜 e) (T : (P).Opens)
    (x : Γ(Twist (d + e), T)) (i : ULift.{u} (Fin (n + 1))) :
    glueComponent (c d) T i ((negativeTwistMultiplication R n d e p).app T x) =
      rO inf_le_right (homogeneousRatioSection R n e p i.down) *
        glueComponent (c (d + e)) T i x := rfl

@[simp]
theorem negativeTwistMultiplication_zero (d e : ℕ) :
    negativeTwistMultiplication R n d e 0 = 0 := by
  apply Scheme.Modules.hom_ext
  intro T
  ext x
  apply glue_ext (c d)
  intro i
  change rO inf_le_right (homogeneousRatioSection R n e 0 i.down) *
      glueComponent (c (d + e)) T i x = glueComponent (c d) T i (0 : Γ(glueOfCocycle (c d), T))
  rw [homogeneousRatioSection_zero, map_zero, zero_mul, map_zero]

theorem negativeTwistMultiplication_add (d e : ℕ) (p q : 𝒜 e) :
    negativeTwistMultiplication R n d e (p + q) =
      negativeTwistMultiplication R n d e p + negativeTwistMultiplication R n d e q := by
  apply Scheme.Modules.hom_ext
  intro T
  ext x
  apply glue_ext (c d)
  intro i
  let h : T ⊓ (U) i ≤ (U) i := inf_le_right
  let v := glueComponent (c (d + e)) T i x
  change rO h (homogeneousRatioSection R n e (p + q) i.down) * v =
    rO h (homogeneousRatioSection R n e p i.down) * v +
      rO h (homogeneousRatioSection R n e q i.down) * v
  rw [homogeneousRatioSection_add, map_add, add_mul]

/-- Homogeneous multiplication regarded as an additive map into sheaf morphisms. -/
def negativeTwistMultiplicationAddHom (d e : ℕ) : 𝒜 e →+ (Twist (d + e) ⟶ Twist d) where
  toFun := negativeTwistMultiplication R n d e
  map_zero' := negativeTwistMultiplication_zero R n d e
  map_add' := negativeTwistMultiplication_add R n d e

private theorem twist_eqToHom_glueComponent {a b : ℕ} (h : a = b) (T : (P).Opens)
    (x : Γ(Twist a, T)) (i : ULift.{u} (Fin (n + 1))) :
    glueComponent (c b) T i ((eqToHom (congrArg (Twist) h)).app T x) =
      glueComponent (c a) T i x := by
  subst b
  simp only [eqToHom_refl, Hom.id_app, AddCommGrpCat.id_apply]

/-- On coordinate components, a polynomial map after `A` multiplies the
component of `A` by the chart ratio. Two forms: the target of `A` written as
the twist or as the glued module, as in the two sides of the composition law. -/
private theorem negativeTwistMultiplication_comp_glueComponent (d e : ℕ) (p : 𝒜 e)
    {M : (P).Modules} (A : M ⟶ Twist (d + e)) (T : (P).Opens) (y : Γ(M, T))
    (i : ULift.{u} (Fin (n + 1))) :
    glueComponent (c d) T i ((A ≫ negativeTwistMultiplication R n d e p).app T y) =
      rO inf_le_right (homogeneousRatioSection R n e p i.down) *
        glueComponent (c (d + e)) T i (A.app T y) :=
  negativeTwistMultiplication_glueComponent R n d e p T (A.app T y) i

private theorem negativeTwistMultiplication_comp_glueComponent_glue (d e : ℕ) (p : 𝒜 e)
    {M : (P).Modules} (A : M ⟶ glueOfCocycle (c (d + e))) (T : (P).Opens) (y : Γ(M, T))
    (i : ULift.{u} (Fin (n + 1))) :
    glueComponent (c d) T i ((A ≫ negativeTwistMultiplication R n d e p).app T y) =
      rO inf_le_right (homogeneousRatioSection R n e p i.down) *
        glueComponent (c (d + e)) T i (A.app T y) :=
  negativeTwistMultiplication_glueComponent R n d e p T (A.app T y) i

/-- Successive polynomial maps of actual twist sheaves agree with the product,
using associativity to identify the source twist. -/
theorem negativeTwistMultiplication_comp (d e f : ℕ) (p : 𝒜 e) (q : 𝒜 f) :
    negativeTwistMultiplication R n (d + e) f q ≫ negativeTwistMultiplication R n d e p =
      eqToHom (congrArg (Twist) (Nat.add_assoc d e f)) ≫
        negativeTwistMultiplication R n d (e + f) (twistHomogeneousProduct R n p q) := by
  apply Scheme.Modules.hom_ext
  intro T
  ext x
  apply glue_ext (c d)
  intro i
  refine (negativeTwistMultiplication_comp_glueComponent_glue R n d e p
    (negativeTwistMultiplication R n (d + e) f q) T x i).trans ?_
  refine Eq.trans ?_ (negativeTwistMultiplication_comp_glueComponent R n d (e + f)
    (twistHomogeneousProduct R n p q) (eqToHom (congrArg (Twist) (Nat.add_assoc d e f))) T x i).symm
  refine (congrArg (_ * ·)
    (negativeTwistMultiplication_glueComponent R n (d + e) f q T x i)).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·)
    (twist_eqToHom_glueComponent R n (Nat.add_assoc d e f) T x i)).symm
  rw [homogeneousRatioSection_product, map_mul, mul_assoc]

end QtSelection.Geometry.Canonical.ProjectiveSpace
