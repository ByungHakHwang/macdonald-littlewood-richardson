import QtSelection.Geometry.Canonical.ProjectiveQuotientSheaf
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj

/-!
# Homogeneous ideal of a closed immersion into projective space

The graded quotient used by the explicit projective Čech model is the
quotient by an actual homogeneous ideal in the polynomial ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial HomogeneousLocalization
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech

namespace QtSelection.Geometry.Canonical

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "F" => ProjSpaceCech.GradedModule.free R n

variable {Y : Scheme.{u}} (i : Y ⟶ projectiveSpace R n)

private def idealOfStableVariables (L : Submodule R P)
    (hL : ∀ (j : Fin (n + 1)) (p : P), p ∈ L → X j * p ∈ L) : Ideal P where
  carrier := L
  zero_mem' := L.zero_mem
  add_mem' := fun hp hq => L.add_mem hp hq
  smul_mem' := fun p q hq => by
    change p * q ∈ L
    induction p using MvPolynomial.induction_on with
    | C c =>
        exact (MvPolynomial.smul_eq_C_mul q c) ▸ L.smul_mem c hq
    | add a b ha hb =>
        rw [add_mul]
        exact L.add_mem ha hb
    | mul_X a j ha =>
        rw [mul_comm a, mul_assoc]
        exact hL j _ ha

private abbrev vanishingPolynomialSubmodule (i : Y ⟶ projectiveSpace R n) : Submodule R P :=
  show Submodule R (F).M from J (A := R) (n := n) i

private theorem vanishingPolynomialSubmodule_component_mem (d : ℕ) (p : P)
    (_hp : p ∈ vanishingPolynomialSubmodule i) :
    (DirectSum.decompose 𝒜 p d : P) ∈ vanishingPolynomialSubmodule i := by
  refine Submodule.iSup_induction
    (motive := fun z => (DirectSum.decompose 𝒜 z d : P) ∈ vanishingPolynomialSubmodule i)
    _ (show p ∈ J i from _hp) (fun e z hz => ?_) ?_ ?_
  · obtain ⟨⟨a, ha⟩, hzero, rfl⟩ := hz
    change (DirectSum.decompose 𝒜 a d : P) ∈ vanishingPolynomialSubmodule i
    rcases eq_or_ne e d with rfl | hne
    · rw [DirectSum.decompose_of_mem_same _ ha]
      exact (mem_J_homogeneous i ha).mpr hzero
    · rw [DirectSum.decompose_of_mem_ne _ ha hne]
      exact (vanishingPolynomialSubmodule i).zero_mem
  · simp only [DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
    exact (vanishingPolynomialSubmodule i).zero_mem
  · intro x y hx hy
    rw [DirectSum.decompose_add, DFinsupp.add_apply, Submodule.coe_add]
    exact (vanishingPolynomialSubmodule i).add_mem hx hy

private theorem vanishingPolynomialSubmodule_mul_X (j : Fin (n + 1)) (p : P)
    (_hp : p ∈ vanishingPolynomialSubmodule i) : X j * p ∈ vanishingPolynomialSubmodule i :=
  J_xMul_stable i j p _hp

/-- The homogeneous ideal tested by the local structure maps of the closed
subscheme on all standard coordinate charts. -/
def closedImmersionHomogeneousIdeal : HomogeneousIdeal 𝒜 where
  toSubmodule := idealOfStableVariables (vanishingPolynomialSubmodule i)
    (vanishingPolynomialSubmodule_mul_X i)
  is_homogeneous' d p hp := vanishingPolynomialSubmodule_component_mem i d p hp

end QtSelection.Geometry.Canonical
