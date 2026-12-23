import QtSelection.Geometry.Canonical.ProjectiveAbsoluteCanonicalLine
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjectiveRegular

/-!
# The coefficient frame for absolute duality on a Ferrers localization
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open KaehlerDifferential
open Module (Basis)

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {k : ℕ}
  (E : FerrersIndex.{u} ((k + 1) + 1)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsPrime]

local notation "A" => CoordinateRing K (ferrersWords E)
local notation "T" => Localization.AtPrime p
local notation "π" => projectiveSpaceToSpec T (k + 1)

/-- A basis of the absolute differentials of the actual local coefficient
ring, of the dimension of the larger Hilbert scheme. -/
def haimanFerrersCoefficientCotangentBasis : Basis (Fin (2 * ((k + 1) + 1))) T
    (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap K T))) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : IsIntegral (ferrersScheme K (Nat.succ_pos (k + 1))) := ferrersScheme_isIntegral K _
  let : IsDomain A := ferrersChart_isDomain_of_isIntegral K E (Nat.succ_pos (k + 1))
  have hr : algebraCotangentRank K T = 2 * ((k + 1) + 1) :=
    finrank_cotangent_atPrime_of_smoothDomain K A p
      (ringKrullDim_ferrersChart_eq K (Nat.succ_pos (k + 1)) E)
  exact (affineBaseCotangentFinBasisAtPrime K A p).reindex (finCongr hr)

/-- In the same coefficient frame, the relative canonical line used by
projective duality identifies with the absolute ambient canonical line. -/
def haimanFerrersProjectiveCanonicalRelativeToAbsoluteIso :
    relativeExteriorCotangentSheaf T (π) (k + 1) ≅
      relativeExteriorCotangentSheaf K ((π) ≫ Spec.algebraMap K T) (2 * ((k + 1) + 1) + (k + 1)) :=
  (projectiveCanonicalLineIso T k).symm ≪≫
    projectiveAbsoluteCanonicalLineIso K T k (haimanFerrersCoefficientCotangentBasis K E p)

end

end QtSelection.Geometry.Character
