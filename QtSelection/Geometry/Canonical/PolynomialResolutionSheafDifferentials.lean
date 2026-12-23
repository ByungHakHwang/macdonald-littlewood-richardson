import QtSelection.Geometry.Canonical.PolynomialResolutionFractions
import QtSelection.Geometry.Canonical.PolynomialResolutionSheafSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# The actual twist differentials of a polynomial resolution
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ProjSpaceCech Opposite TopologicalSpace
open AlgebraicGeometry.ProjSpace Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u


variable {R : Type u} [CommRing R] {m lower length : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "pDim" => (m + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R

variable {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (P : FiniteGradedFreeResolution M length)

/-- Each term of the native complex is a finite biproduct of actual
negative projective twists, with the given resolution's shifts. -/
abbrev polynomialResolutionTwistTerm (i : ℕ) : (projectiveSpace R (m + 1)).Modules :=
  projectiveTwistSheafBiproduct R m (P.homogeneousBasis i).degree

/-- The actual differential whose coefficients are the polynomial entries
of the graded resolution in its prescribed homogeneous bases. -/
def polynomialResolutionTwistDifferential (i : ℕ) :
    polynomialResolutionTwistTerm P (i + 1) ⟶ polynomialResolutionTwistTerm P i :=
  polynomialResolutionTwistSheafMap (P.differential i) (P.homogeneousBasis (i + 1)) (P.homogeneousBasis i)

theorem coordinateIntersection_singleton (k : Fin (m + 1 + 1)) :
    coordinateIntersection R pDim {k} = standardOpen R pDim k := by
  change Proj.basicOpen 𝒜 (∏ j ∈ {k}, MvPolynomial.X j) = standardOpen R pDim k
  rw [Finset.prod_singleton]

theorem isAffineOpen_coordinateIntersection_singleton (k : Fin (m + 1 + 1)) :
    IsAffineOpen (coordinateIntersection R pDim {k}) := by
  rw [coordinateIntersection_singleton]
  exact Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X R k) Nat.zero_lt_one

theorem exists_mem_coordinateIntersection_singleton (y : projectiveSpace R (m + 1)) :
    ∃ k : Fin (m + 1 + 1), y ∈ coordinateIntersection R pDim {k} := by
  have h : y ∈ ⨆ k, twistingCover R pDim k := by rw [iSup_twistingCover]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp h
  refine ⟨k.down, ?_⟩
  rw [coordinateIntersection_singleton]
  exact hk

/-- Exactness transports through a commuting diagram of additive groups
whose vertical maps are linear equivalences over the fixed base ring. -/
theorem functionExact_of_linearEquiv_diagram
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type u} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    [Module R A₁] [Module R A₂] [Module R A₃] [Module R B₁] [Module R B₂] [Module R B₃]
    (e₁ : A₁ ≃ₗ[R] B₁) (e₂ : A₂ ≃ₗ[R] B₂) (e₃ : A₃ ≃ₗ[R] B₃)
    {f : A₁ → A₂} {g : A₂ → A₃} {f' : B₁ → B₂} {g' : B₂ → B₃}
    (hf : ∀ x, f' (e₁ x) = e₂ (f x)) (hg : ∀ x, g' (e₂ x) = e₃ (g x))
    (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y
  obtain ⟨a, rfl⟩ := e₂.surjective y
  rw [hg, ← e₃.map_zero, e₃.injective.eq_iff, h a]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e₁ x, (hf x).trans (congrArg e₂ hx)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a', rfl⟩ := e₁.surjective x
    rw [hf] at hx
    exact ⟨a', e₂.injective hx⟩

/-- On any nonempty coordinate intersection, consecutive differentials of
the actual twist terms induce exact section maps. -/
theorem polynomialResolutionTwistDifferential_exact_app
    {I : Finset (Fin (m + 1 + 1))} (k : Fin (m + 1 + 1)) (hk : k ∈ I) (i : ℕ) :
    Function.Exact ((polynomialResolutionTwistDifferential P (i + 1)).app (coordinateIntersection R pDim I))
      ((polynomialResolutionTwistDifferential P i).app (coordinateIntersection R pDim I)) := by
  let e (j : ℕ) := polynomialResolutionTwistSectionEquiv k hk (P.homogeneousBasis j)
  exact functionExact_of_linearEquiv_diagram (e (i + 2)) (e (i + 1)) (e i)
    (polynomialResolutionTwistSheafMap_fraction_action k hk _ _ _)
    (polynomialResolutionTwistSheafMap_fraction_action k hk _ _ _)
    (polynomialResolutionFraction_exact P I i)

end QtSelection.Geometry.Canonical.ProjectiveSpace
