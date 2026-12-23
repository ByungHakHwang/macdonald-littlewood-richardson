import QtSelection.Geometry.Canonical.ProjectiveFiniteTwistGenerators
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjectiveCohomology

/-!
# The finite ordered coefficient algebra in the localized Haiman diagram
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Canonical.ProjectiveSpace Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "B" => reducedOrderedChartRing K E
local notation "D" => T ⊗[A] B
local notation "Y" => haimanFerrersOrdered K E T
local notation "p" => haimanFerrersToOrdinary K E T
local notation "j" => haimanFerrersOrdinaryToProjective K E T
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

omit [Algebra ℚ K] [Algebra K T] [IsScalarTower K A T] in
/-- The affine algebra of the larger ordered chart remains finite after
extending the Ferrers coefficient ring. -/
theorem haimanFerrersOrderedAlgebra_finite : Module.Finite T (D) := by
  let : Module.Finite A B := reducedOrderedChartRing_finite K E (Nat.succ_pos (k + 1))
  exact Module.Finite.base_change A T B

/-- The true iterated direct image has finite sections on all standard
charts of the ambient projective space. -/
theorem haimanFerrersProjectiveDirectImage_hasFiniteChartSections :
    HasFiniteChartSections T (k + 1) (haimanFerrersProjectiveDirectImage K E T) := by
  intro i
  let U := ProjSpace.twistingCover T (k + 1) i
  let V := (j) ⁻¹ᵁ U
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _
    (ProjSpace.X_mem_one T (k + 1) i.down) one_pos
  apply moduleFinite_affineSections_of_finitePushforward_of_moduleFinite (j) _ U hU
  apply moduleFinite_affineSections_of_finitePushforward_of_moduleFinite (p) _ V (hU.preimage (j))
  change Module.Finite Γ(Y, (p) ⁻¹ᵁ V) Γ(Y, (p) ⁻¹ᵁ V)
  infer_instance

end QtSelection.Geometry.Character
