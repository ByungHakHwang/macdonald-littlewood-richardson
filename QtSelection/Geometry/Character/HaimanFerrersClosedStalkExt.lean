import QtSelection.Geometry.Canonical.ClosedFiniteFlatStructureStalkExt
import QtSelection.Geometry.Canonical.PolynomialResolutionTwistStalkConcentration
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjectiveRegular

/-!
# Concentration of the augmentation's Ext in the localized Haiman ambient
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian MvPolynomial

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace MonomialChart.Atlas MonomialChart.Representable
open QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
-- Use the semiring projection of the coefficient ring used by the actual
-- projective presentation. The separate Ore instance selects a different
-- polynomial coefficient structure during elaboration.
set_option quotPrecheck false
set_option hygiene false
local notation "T" => Localization.AtPrime 𝔭
local notation "Y" => haimanFerrersOrdered K E T
local notation "p" => haimanFerrersToOrdinary K E T
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "Z" => projectiveSpace T (k + 1)
local notation "F" => Functor.obj (Scheme.Modules.pushforward i)
  (Functor.obj (Scheme.Modules.pushforward p) (SheafOfModules.unit (Scheme.ringCatSheaf (Y))))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (𝔭 : Ideal (CoordinateRing K (ferrersWords E))) [𝔭.IsPrime]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- At every point of the actual projective ambient, the direct image
has stalk Ext concentrated in the relative projective dimension. -/
theorem extHaimanFerrersProjectiveStalk_subsingleton (y : Z) (n : ℕ) (hn : n ≠ k + 1) :
    Subsingleton (Ext (schemeModuleStalk F y) (ModuleCat.of ((Z).presheaf.stalk y) ((Z).presheaf.stalk y)) n) := by
  let : IsLocallyNoetherian (Z) := LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToSpec T (k + 1))
  let _ (z : Z) : IsNoetherianRing ((Z).presheaf.stalk z) := inferInstance
  exact extClosedFiniteFlatStructureStalk_subsingleton p i (k + 1)
    (haimanFerrersProjective_exists_regularEquations K E 𝔭) y n hn

/-- For a native twist resolution of the actual ordered direct image, the
canonical dual has cohomology only in the relative projective dimension. -/
theorem haimanFerrersTwistDualComplex_concentrated {lower len : ℕ}
    {M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin ((k + 1) + 1))) lower}
    (P : FiniteGradedFreeResolution M len)
    (g : polynomialResolutionTwistCochainComplex P ⟶ (CochainComplex.singleFunctor (Z).Modules 0).obj F)
    [QuasiIso g] :
    (polynomialResolutionTwistDualComplex P).IsGE (k + 1 : ℕ) ∧
      (polynomialResolutionTwistDualComplex P).IsLE (k + 1 : ℕ) :=
  polynomialResolutionTwistDualComplex_concentrated P F g (k + 1) fun x n hn _ ↦
    extHaimanFerrersProjectiveStalk_subsingleton K E 𝔭 x n hn

/-- The off-degree cohomology vanishes in the native form used by the
projective duality comparison. -/
theorem haimanFerrersTwistDualComplex_homology_isZero_of_ne {lower len : ℕ}
    {M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin ((k + 1) + 1))) lower}
    (P : FiniteGradedFreeResolution M len)
    (g : polynomialResolutionTwistCochainComplex P ⟶ (CochainComplex.singleFunctor (Z).Modules 0).obj F)
    [QuasiIso g] (r : ℤ) (hr : r ≠ ((k + 1 : ℕ) : ℤ)) :
    CategoryTheory.Limits.IsZero ((polynomialResolutionTwistDualComplex P).homology r) := by
  let h := haimanFerrersTwistDualComplex_concentrated K E 𝔭 P g
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · let := h.1
    exact (polynomialResolutionTwistDualComplex P).isZero_of_isGE _ _ hlt
  · let := h.2
    exact (polynomialResolutionTwistDualComplex P).isZero_of_isLE _ _ hgt

end QtSelection.Geometry.Character
