import QtSelection.Geometry.Canonical.PolynomialResolutionSheafDifferentials
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistBiproductQuasicoherence
import QtSelection.Geometry.Cohomology.AffineSectionsDetectExact

/-!
# The native complex of twists associated to a graded free resolution
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProjSpaceCech Opposite
open AlgebraicGeometry.ProjSpace Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {m lower length : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra CategoryTheory.Abelian.hasFiniteBiproducts

local notation "pDim" => (m + 1)

variable {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (P : FiniteGradedFreeResolution M length)
/-- Each native resolution term is quasicoherent. -/
instance polynomialResolutionTwistTerm_isQuasicoherent (i : ℕ) :
    (polynomialResolutionTwistTerm P i).IsQuasicoherent :=
  projectiveTwistSheafBiproduct_isQuasicoherent R m (P.homogeneousBasis i).degree

local notation "U" => (fun k : Fin (m + 1 + 1) ↦ coordinateIntersection R pDim (Singleton.singleton k))

theorem polynomialResolutionTwistDifferential_comp_zero (i : ℕ) :
    polynomialResolutionTwistDifferential P (i + 1) ≫ polynomialResolutionTwistDifferential P i = 0 := by
  apply schemeModule_hom_ext_of_affineCover_sections _ _ U
    isAffineOpen_coordinateIntersection_singleton exists_mem_coordinateIntersection_singleton
  intro k
  ext x
  exact (polynomialResolutionTwistDifferential_exact_app P k (Finset.mem_singleton_self k) i).apply_apply_eq_zero x

/-- The bounded native chain complex of twist sheaves with its polynomial
differential. -/
def polynomialResolutionTwistComplex : ChainComplex (projectiveSpace R (m + 1)).Modules ℕ :=
  ChainComplex.of (polynomialResolutionTwistTerm P) (polynomialResolutionTwistDifferential P)
    (polynomialResolutionTwistDifferential_comp_zero P)

@[simp]
theorem polynomialResolutionTwistComplex_X (i : ℕ) :
    (polynomialResolutionTwistComplex P).X i = polynomialResolutionTwistTerm P i := rfl

@[simp]
theorem polynomialResolutionTwistComplex_d (i : ℕ) :
    (polynomialResolutionTwistComplex P).d (i + 1) i = polynomialResolutionTwistDifferential P i :=
  ChainComplex.of_d (V := (projectiveSpace R (m + 1)).Modules) _ _ i

/-- The native twist resolution has no terms above the given bound. -/
theorem polynomialResolutionTwistTerm_isZero [Nontrivial R] {i : ℕ} (hi : length < i) :
    IsZero (polynomialResolutionTwistTerm P i) := by
  let b := P.homogeneousBasis i
  let := P.zero_above i hi
  have : IsEmpty (Fin b.rank) :=
    ⟨fun j ↦ b.basis.ne_zero j (Subsingleton.elim _ _)⟩
  apply (IsZero.iff_id_eq_zero _).mpr
  apply biproduct.hom_ext
  intro j
  exact isEmptyElim j

/-- The native sheaf differentials are exact at every positive degree
by localization from the graded module resolution. -/
theorem polynomialResolutionTwistComplex_exactAt_succ (i : ℕ) :
    (polynomialResolutionTwistComplex P).ExactAt (i + 1) := by
  let C := polynomialResolutionTwistComplex P
  apply (C.exactAt_iff' (i + 2) (i + 1) i (ComplexShape.prev_eq' _ rfl)
    (ComplexShape.next_eq' _ rfl)).mpr
  let S := ShortComplex.mk (polynomialResolutionTwistDifferential P (i + 1))
    (polynomialResolutionTwistDifferential P i) (polynomialResolutionTwistDifferential_comp_zero P i)
  suffices hs : S.Exact by
    change (ShortComplex.mk (C.d (i + 2) (i + 1)) (C.d (i + 1) i) _).Exact
    simpa only [C, polynomialResolutionTwistComplex_d] using hs
  let : S.X₁.IsQuasicoherent := polynomialResolutionTwistTerm_isQuasicoherent P (i + 2)
  let : S.X₂.IsQuasicoherent := polynomialResolutionTwistTerm_isQuasicoherent P (i + 1)
  let : S.X₃.IsQuasicoherent := polynomialResolutionTwistTerm_isQuasicoherent P i
  exact schemeModule_exact_of_affineCover_sections S U isAffineOpen_coordinateIntersection_singleton
    exists_mem_coordinateIntersection_singleton (fun k ↦
      polynomialResolutionTwistDifferential_exact_app P k (Finset.mem_singleton_self k) i)

end QtSelection.Geometry.Canonical.ProjectiveSpace
