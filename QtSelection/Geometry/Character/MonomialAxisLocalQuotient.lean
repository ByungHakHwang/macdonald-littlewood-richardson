import QtSelection.Geometry.Column.MonomialLocalFiber
import QtSelection.Geometry.Character.KoszulLabelAction

/-!
# The finite local ordered-axis quotient with its label representation
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev labels (n : ℕ) : Type := OrderedLabel.{0} n
private abbrev index (ν : YoungDiagram) : FerrersIndex.{0} ν.card := diagramFerrersIndex ν
local notation "L" => labels μ.card
local notation "D" => index μ
local notation "A" => monomialChartLocalRing K μ
local notation "B" => monomialOrderedLocalRing K μ

/-- One selected coordinate of every label, in the standard finite order. -/
abbrev monomialAxisLocalEquations (axis : Bool) (i : Fin μ.card) : B :=
  monomialOrderedLocalCoordinate K μ (ULift.up i, axis)

local notation "eqs" => monomialAxisLocalEquations K μ

/-- The axis quotient as a module over the local Hilbert base. -/
abbrev monomialAxisLocalQuotient (axis : Bool) : ModuleCat A :=
  Koszul.restrictedQuotient A (eqs axis)

theorem monomialAxisLocalEquations_relabel (axis : Bool) (σ : Equiv.Perm L) (i : L) :
    monomialOrderedLocalRelabel K μ σ (Koszul.finEquations (eqs axis) i) =
      Koszul.finEquations (eqs axis) (σ i) :=
  orderedChartFiberRelabel_coordinate K D A σ (i, axis)

/-- The quotient relabelling, with the scalar action restricted to the local base. -/
abbrev monomialAxisLocalQuotientRelabel (axis : Bool) (σ : Equiv.Perm L) :
    monomialAxisLocalQuotient K μ axis ⟶ monomialAxisLocalQuotient K μ axis :=
  Koszul.restrictedQuotientRelabel A (eqs axis) (monomialOrderedLocalRelabel K μ σ) σ
    (monomialAxisLocalEquations_relabel K μ axis σ)

/-- The finite local axis quotient inherits the label permutation representation. -/
def monomialAxisLocalQuotientRepresentation (hμ : 0 < μ.card) (axis : Bool) :
    Representation A (Equiv.Perm L) (monomialAxisLocalQuotient K μ axis) where
  toFun σ := (monomialAxisLocalQuotientRelabel K μ axis σ).hom
  map_one' := by
    let I := Ideal.span (Set.range (Koszul.finEquations (eqs axis)))
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (show B ⧸ I from z)
    change Ideal.Quotient.mk I (monomialOrderedLocalRelabel K μ 1 x) = Ideal.Quotient.mk I x
    rw [monomialOrderedLocalRelabel, orderedChartFiberRelabel_one K D A hμ]
    rfl
  map_mul' σ τ := by
    let I := Ideal.span (Set.range (Koszul.finEquations (eqs axis)))
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (show B ⧸ I from z)
    change Ideal.Quotient.mk I (monomialOrderedLocalRelabel K μ (σ * τ) x) =
      Ideal.Quotient.mk I (monomialOrderedLocalRelabel K μ σ (monomialOrderedLocalRelabel K μ τ x))
    exact congrArg (fun f : B →ₐ[A] B ↦ Ideal.Quotient.mk I (f x))
      (orderedChartFiberRelabel_mul K D A hμ σ τ)

/-- Each local ordered-axis quotient is finite over the Hilbert local ring. -/
theorem monomialAxisLocalQuotient_finite (hμ : 0 < μ.card) (axis : Bool) :
    Module.Finite A (monomialAxisLocalQuotient K μ axis) := by
  let I := Ideal.span (Set.range (Koszul.finEquations (eqs axis)))
  let _ : Module.Finite A B := orderedChartFiberRing_finite K D A hμ
  let f : B →ₗ[A] monomialAxisLocalQuotient K μ axis :=
    { toFun := Ideal.Quotient.mk I
      map_add' := map_add (Ideal.Quotient.mk I)
      map_smul' := fun r x ↦ by
        change Ideal.Quotient.mk I (r • x) = Ideal.Quotient.mk I ((algebraMap A B r) * x)
        exact congrArg (Ideal.Quotient.mk I) (Algebra.smul_def r x) }
  exact Module.Finite.of_surjective f Ideal.Quotient.mk_surjective

end QtSelection.Geometry.Character
