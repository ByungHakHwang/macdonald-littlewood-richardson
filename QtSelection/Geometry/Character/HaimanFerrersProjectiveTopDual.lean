import QtSelection.Geometry.Canonical.PolynomialResolutionTwistTopDual
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjectiveAdjunctionData
import QtSelection.Geometry.Character.HaimanFerrersProjectiveCohomology

/-!
# The actual top dual sheaf of the localized Haiman projective resolution
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory
open HomologicalComplex MvPolynomial

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable
open QtSelection.Algebra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

set_option quotPrecheck false

set_option hygiene false
local notation "T" => Localization.AtPrime p
local notation "X₀" => haimanFerrersOrdinary K E T
local notation "Y₀" => haimanFerrersOrdered K E T
local notation "P" => projectiveSpace T (k + 1)
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "q" => haimanFerrersToOrdinary K E T
local notation "π" => projectiveSpaceToSpec T (k + 1)
local notation "πK" => (π) ≫ Spec.algebraMap K T
local notation "O" => structureModule (Y₀)
local notation "G" => (Scheme.Modules.pushforward (q)).obj (O)
local notation "F" => haimanFerrersProjectiveDirectImage K E T
local notation "dSource" => (2 * ((k + 1) + 1))
local notation "Q" => relativeExteriorCotangentSheaf K ((i) ≫ (πK)) dSource
local notation "J" => (Scheme.Modules.pushforward (i)).obj (schemeModuleInternalHom (G) (Q))
local notation "r" => ((k + 1 : ℕ) : ℤ)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- Adjunction identifies the actual relative top dual with the direct image
of the canonical dual of the ordered structure. The comparison sends every
compatible lift to the induced precomposition on this canonical dual. -/
theorem exists_haimanFerrersProjectiveTopDualIso {lower len : ℕ}
    {M : FiniteGradedModule (polynomialHomogeneousGrade T (Fin ((k + 1) + 1))) lower}
    (C : FiniteGradedFreeResolution M len)
    (a : polynomialResolutionTwistComplex (R := T) (m := k) C ⟶ (ChainComplex.single₀ (P).Modules).obj (F))
    [QuasiIso a] (hLower : (k + 1) + 1 ≤ lower) :
    ∃ e : (polynomialResolutionTwistDualComplex (R := T) (m := k) C).homology (r) ≅ (J),
      ∀ (u : polynomialResolutionTwistComplex (R := T) (m := k) C ⟶ polynomialResolutionTwistComplex (R := T) (m := k) C) (φ : (G) ⟶ (G)),
        u ≫ a = a ≫ (ChainComplex.single₀ (P).Modules).map ((Scheme.Modules.pushforward (i)).map φ) →
        homologyMap (polynomialResolutionTwistDualMap (R := T) (m := k) C u) (r) ≫ e.hom =
          e.hom ≫ (Scheme.Modules.pushforward (i)).map (schemeModuleInternalHomPrecomp (N := Q) φ) := by
  let : IsLocallyNoetherian (P) := LocallyOfFiniteType.isLocallyNoetherian (π)
  let : IsLocallyNoetherian (X₀) := LocallyOfFiniteType.isLocallyNoetherian (i)
  exact exists_projectiveTwistTopDualIso K T (k := k) (s := dSource) (X := X₀) (Y := Y₀)
    (i) (q) (πK) C a hLower
    (haimanFerrersProjectiveAdjunctionCanonicalIso K E p)
    (haimanFerrersOrderedCanonicalDualStalkEval_bijective K E p)
    (haimanFerrersProjective_exists_affineTopDualData K E p)

end

end QtSelection.Geometry.Character
