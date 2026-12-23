import QtSelection.Geometry.Canonical.ProjectiveFiniteTwistPresentation
import QtSelection.Geometry.Canonical.ProjectiveSectionExtension
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMorphism

/-!
# Homogeneous polynomial presentation of a projective sheaf
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "P" => projectiveSpace R (m + 1)
local notation "B" => projectiveTwistSheafBiproduct R m

/-- On projective space of positive dimension over a Noetherian base,
a quasi-coherent sheaf with finite chart sections is the cokernel of a
homogeneous polynomial matrix between finite families of negative twists.
Both sets of twist exponents may be bounded below arbitrarily. -/
theorem exists_projectivePolynomialPresentation (M : (P).Modules)
    (hM : M.IsQuasicoherent) (hFin : HasFiniteChartSections R (m + 1) M) (D : ℕ) :
    ∃ (I J : Type u) (_ : Fintype I) (_ : Fintype J) (a : I → ℕ) (b : J → ℕ)
      (p : ∀ i j, ProjectiveTwistMatrixEntry R m (b j) (a i)) (g : B a ⟶ M),
      (∀ i, D ≤ a i) ∧ (∀ j, D ≤ b j) ∧ (∀ i j, a i ≤ b j) ∧
      ∃ h : projectiveTwistSheafMatrixMap R m b a p ≫ g = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ g h)) := by
  have hExt : ∀ Q : (P).Modules, Q.IsQuasicoherent → HasTwistExtensions R (m + 1) Q := by
    intro Q hQ i s e
    exact exists_negativeTwistMorphism_of_chartSection Q i.down s e
  obtain ⟨I, J, hI, hJ, a, b, f, g, hDa, hDb, hab, hfg, hf⟩ :=
    exists_finiteTwistPresentation_of_extensions R (m + 1) M hM hFin hExt D
  obtain ⟨p, hp⟩ := projectiveTwistSheafMatrixMap_surjective R m b a f
  subst f
  exact ⟨I, J, hI, hJ, a, b, p, g, hDa, hDb, hab, hfg, hf⟩

/-- Finite type supplies the chart finiteness in the homogeneous
polynomial presentation. -/
theorem exists_projectivePolynomialPresentation_of_isFiniteType (M : (P).Modules)
    (hM : M.IsQuasicoherent) (hFin : M.IsFiniteType) (D : ℕ) :
    ∃ (I J : Type u) (_ : Fintype I) (_ : Fintype J) (a : I → ℕ) (b : J → ℕ)
      (p : ∀ i j, ProjectiveTwistMatrixEntry R m (b j) (a i)) (g : B a ⟶ M),
      (∀ i, D ≤ a i) ∧ (∀ j, D ≤ b j) ∧ (∀ i j, a i ≤ b j) ∧
      ∃ h : projectiveTwistSheafMatrixMap R m b a p ≫ g = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ g h)) :=
  exists_projectivePolynomialPresentation R m M hM
    (hasFiniteChartSections_of_isFiniteType R (m + 1) M hM hFin) D

end QtSelection.Geometry.Canonical.ProjectiveSpace
