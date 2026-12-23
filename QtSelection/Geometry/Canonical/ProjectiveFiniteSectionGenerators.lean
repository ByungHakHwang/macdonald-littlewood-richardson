import QtSelection.Geometry.Canonical.ProjectiveFiniteTwistGenerators
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionEvaluation
import QtSelection.Geometry.Canonical.ProjectiveSectionExtension
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Finite homogeneous generators of projective sections
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u


attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => standardOpen R N
local notation "H" => projectiveGradedSectionPiece R N F

/-- Finitely many actual twist sections whose frame evaluations span on
each standard affine chart. -/
structure ProjectiveFiniteSectionGenerators (lower : ℕ) where
  index : Type u
  [finite : Finite index]
  degree : index → ℕ
  degree_le : ∀ j, lower ≤ degree j
  sectionMap : ∀ j, H (degree j)
  spans : ∀ i : I, Submodule.span Γ(P, U i)
    (Set.range fun j ↦ projectiveGradedSectionEval (R := R) (m := m) (F := F)
      i (degree j) (sectionMap j)) = ⊤

attribute [instance] ProjectiveFiniteSectionGenerators.finite

/-- Finite chart sections and quasi-coherence supply finite homogeneous
generators above any chosen lower grading bound. -/
theorem nonempty_projectiveFiniteSectionGenerators [F.IsQuasicoherent]
    (hF : HasFiniteChartSections R N F) (lower : ℕ) :
    Nonempty (ProjectiveFiniteSectionGenerators (F := F) lower) := by
  have hs (i : I) := (hF (ULift.up i)).fg_top
  choose s hs using hs
  have hl (i : I) (t : s i) := exists_negativeTwistMorphism_of_chartSection F i t.val lower
  choose d hd φ hφ using hl
  let M : Type u := Σ i : I, s i
  let k : M → ℕ := fun p ↦ d p.1 p.2
  let e : ∀ p : M, H (k p) := fun p ↦ φ p.1 p.2
  refine ⟨{
    index := M
    finite := inferInstance
    degree := k
    degree_le := fun p ↦ hd p.1 p.2
    sectionMap := e
    spans := fun i ↦ ?_ }⟩
  apply top_unique
  rw [← hs i]
  apply Submodule.span_mono
  intro t ht
  exact ⟨⟨i, ⟨t, ht⟩⟩, hφ i ⟨t, ht⟩⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
