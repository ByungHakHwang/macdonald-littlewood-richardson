import QtSelection.Geometry.Canonical.ExtOfPairedDerivedSectionsNaturality
import QtSelection.Geometry.Canonical.PolynomialResolutionProjectiveExt
import QtSelection.Geometry.Canonical.PolynomialResolutionTwistCechPairing
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

-- This module meets the abelian structure of modules elaborated before
-- `projectiveModulesAbelian`, so it keeps that structure.
attribute [-instance] QtSelection.Geometry.Canonical.ProjectiveSpace.projectiveModulesAbelian

/-!
# Naturality of projective duality for the native graded resolution

The graded free resolution over the polynomial ring gives a bounded
complex of actual negative twisting sheaves. Its genuine canonical
internal-Hom dual has complementary positive twists. The paired Čech
calculation of Ext uses these two complexes.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex HomologicalComplex
open QtSelection.Geometry.Cohomology QtSelection.Algebra

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] [Nontrivial R] {m lower len : ℕ}
  {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
  (P : FiniteGradedFreeResolution M len) (hLower : m + 2 ≤ lower)

local notation "N" => (m + 1)
local notation "J" => ((m + 1 : ℕ) : ℤ)
local notation "CP" => projectiveSpace R (m + 1)
local notation "F" => (𝟙 CP) ≫ projectiveSpaceToSpec R N
local notation "V" => stdCoverPullback (𝟙 CP)
local notation "hV" => standardProjectiveCover_isAffineInter R N
local notation "Γ" => schemeLinearSections F ⊤
local notation "C" => polynomialResolutionTwistCochainComplex P
local notation "D" => polynomialResolutionTwistDualComplex P

local notation "hCterms" => polynomialResolutionTwistCochainTerm_isQuasicoherent P
local notation "hDterms" => polynomialResolutionTwistDualTerm_isQuasicoherent P hLower

local notation "hCH" => schemeComplexHomology_isQuasicoherent C 0 hCterms
local notation "hDH" => schemeComplexHomology_isQuasicoherent D J hDterms

variable (h0 : ∀ p, p ≠ 0 → IsZero ((polynomialResolutionTwistCochainComplex P).homology p))
  (h0' : ∀ p : ℤ, p ≠ ((m + 1 : ℕ) : ℤ) → IsZero ((polynomialResolutionTwistDualComplex P).homology p))
  (A : ModuleCat.{u} R)
  (hA : (schemeLinearSections ((𝟙 (projectiveSpace R (m + 1))) ≫
      projectiveSpaceToSpec R (m + 1)) ⊤).obj ((polynomialResolutionTwistCochainComplex P).homology 0) ≅ A)
  (hAcyc : HasAcyclicLinearGlobalSections
    ((𝟙 (projectiveSpace R (m + 1))) ≫ projectiveSpaceToSpec R (m + 1))
    ((polynomialResolutionTwistCochainComplex P).homology 0))

include hLower h0 h0' hAcyc in
set_option maxHeartbeats 1500000 in
/-- In degree zero the projective comparison takes values in actual global sections. It sends
precomposition to the map on sections induced by the actual canonical internal-Hom comparison. -/
theorem exists_polynomialResolutionProjectiveExtZeroEquiv :
    ∃ E : Ext A (ModuleCat.of R R) 0 ≃ₗ[R] (Γ).obj ((D).homology J),
      ∀ (g : polynomialResolutionTwistComplex P ⟶ polynomialResolutionTwistComplex P) (b : A ⟶ A),
        (Γ).map (homologyMap (polynomialResolutionTwistCochainMap P g) 0) ≫ hA.hom = hA.hom ≫ b →
        ∀ x : Ext A (ModuleCat.of R R) 0, E ((Ext.mk₀ b).comp x (by omega)) =
          (Γ).map (homologyMap (polynomialResolutionTwistDualMap P g) J) (E x) := by
  let _ : CochainComplex.IsStrictlyGE (C) (-(len : ℤ)) := polynomialResolutionTwistCochainComplex_isStrictlyGE P
  let _ : CochainComplex.IsStrictlyGE (D) 0 := polynomialResolutionTwistDualComplex_isStrictlyGE P
  let _ : CochainComplex.IsStrictlyLE (D) len := polynomialResolutionTwistDualComplex_isStrictlyLE P
  exact ⟨_, fun g b hb x =>
    extZeroLinearEquivOfPairedGlobalSections_precomp F (V) (hV) (C) (D) (-(len : ℤ)) 0 0 len J
      (polynomialResolutionTwistCechColumn_isZero P hLower)
      (polynomialResolutionTwistDualCechColumn_isZero P hLower)
      (polynomialResolutionTwistCechRow_projective P hLower)
      (polynomialResolutionTwistCechDualIso P hLower)
      hCterms hDterms hCH hDH h0 h0' A hA hAcyc
      (polynomialResolutionTwistCochainMap P g) (polynomialResolutionTwistDualMap P g) b hb
      (polynomialResolutionTwistCechDualIso_naturality P hLower g) x⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
