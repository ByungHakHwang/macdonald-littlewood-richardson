import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.SchemeModuleDualTensorInternalHomNaturality
import QtSelection.Geometry.Character.HaimanFerrersProjectiveAdjunctionData
import QtSelection.Geometry.Character.HaimanFerrersTwistedDualPullbackAction

/-!
# The internal Hom form of the localized Haiman twisted dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

set_option quotPrecheck false

set_option hygiene false
local notation "T" => Localization.AtPrime p
local notation "X" => haimanFerrersOrdinary K E T
local notation "Y" => haimanFerrersOrdered K E T
local notation "i" => haimanFerrersOrdinaryToProjective K E T
local notation "q" => haimanFerrersToOrdinary K E T
local notation "πK" => projectiveSpaceToSpec T (k + 1) ≫ Spec.algebraMap K T
local notation "G" => (Scheme.Modules.pushforward q).obj (structureModule Y)
local notation "W" => haimanFerrersOrdinaryCanonicalSheaf K E p.primeCompl
local notation "Q" => relativeExteriorCotangentSheaf K ((i) ≫ (πK)) (2 * ((k + 1) + 1))
local notation "B" => haimanFerrersOrdinaryTwistedDualSheaf K E p.primeCompl
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

private def haimanFerrersAdjunctionSourceCanonicalIso : (W) ≅ (Q) :=
  eqToIso (congrArg (fun f ↦ relativeExteriorCotangentSheaf K f (2 * ((k + 1) + 1)))
    (haimanFerrersAffine_absoluteStructure K E p).symm)

private theorem haimanFerrersStructureImage_sections_finiteProjective (U : (X).affineOpens) :
    Module.Finite Γ(X, U.1) Γ(G, U.1) ∧ Module.Projective Γ(X, U.1) Γ(G, U.1) := by
  let : Flat (q) := inferInstance
  exact schemeModuleUnitPushforward_sections_finite_projective (q) U.1 U.2

private abbrev haimanFerrersTwistedDualInternalHomComparison :=
  letI : (structureModule Y).IsQuasicoherent := structureUnit_isQuasicoherent Y
  letI : (G).IsQuasicoherent := isQuasicoherent_affinePushforward (q) _
  schemeModuleTwistedDualInternalHomComparison (Z := X) (G) (L := W) (L' := Q)
    (haimanFerrersAdjunctionSourceCanonicalIso K E p) (haimanFerrersStructureImage_sections_finiteProjective K E p)

/-- The ordinary nested twisted dual is the internal Hom with values in
the source canonical line of the actual projective immersion. -/
def haimanFerrersTwistedDualInternalHomIso : (B) ≅ schemeModuleInternalHom (G) (Q) :=
  (haimanFerrersTwistedDualInternalHomComparison K E p).1

/-- The comparison retains precomposition for each scalar of the actual
ordered source. -/
theorem haimanFerrersTwistedDualInternalHomIso_scalar (r : Γ(Y, ⊤)) :
    haimanFerrersTwistedDualScalar K E p.primeCompl r ≫ (haimanFerrersTwistedDualInternalHomIso K E p).hom =
    (haimanFerrersTwistedDualInternalHomIso K E p).hom ≫ schemeModuleInternalHomPrecomp (N := Q)
      ((Scheme.Modules.pushforward q).map (schemeModuleGlobalScalar (structureModule Y) r)) :=
  (haimanFerrersTwistedDualInternalHomComparison K E p).2
    ((Scheme.Modules.pushforward q).map (schemeModuleGlobalScalar (structureModule Y) r))

end

end QtSelection.Geometry.Character
