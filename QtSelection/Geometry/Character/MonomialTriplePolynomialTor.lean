import QtSelection.Geometry.Character.MonomialTripleChartBaseChange
import QtSelection.Geometry.Character.PolynomialDifferenceTor

/-!
# Polynomial evaluation coordinates of the three monomial fibres
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication Punctual Koszul


variable (K : Type) [Field K] {n m : ℕ} (D E F : YoungDiagram)
variable (hD : D.card = n) (hE : E.card = m) (hF : F.card = n + m)

local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K F
local notation "V" => F₁ ⊗[K] F₂
local notation "W" => V ⊗[K] F₃

local instance monomialPolynomialTorInputRing : CommRing V :=
  @Algebra.TensorProduct.instCommRing K F₁ F₂ inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialPolynomialTorInputAlgebra : Algebra K V :=
  Algebra.TensorProduct.leftAlgebra (R := K) (S := K) (A := F₁) (B := F₂)
local instance monomialPolynomialTorTripleRing : CommRing W :=
  @Algebra.TensorProduct.instCommRing K V F₃ inferInstance inferInstance inferInstance inferInstance inferInstance

private def polynomialTorCardLabel {d e : ℕ} (h : d = e) (i : OrderedLabel.{0} e) : OrderedLabel.{0} d :=
  Equiv.ulift.symm (Fin.cast h.symm i.down)

/-- The polynomial variables evaluate on the two ordered input blocks at the
corresponding monomial fibre coordinates. -/
def monomialOrderedInputEvaluationCoordinates (i : Fin (2 * (n + m))) : V :=
  let v := (orderedLabelCoordinateEquivFin (n + m)).symm i
  orderedAppend
    (fun j ↦ monomialIsospectralFiberCoordinate K D (polynomialTorCardLabel hD j, v.2) ⊗ₜ[K] (1 : F₂))
    (fun j ↦ (1 : F₁) ⊗ₜ[K] monomialIsospectralFiberCoordinate K E (polynomialTorCardLabel hE j, v.2)) v.1

/-- The output polynomial variables evaluate at the labelled coordinates of
the output monomial fibre. -/
def monomialOrderedOutputEvaluationCoordinates (i : Fin (2 * (n + m))) : F₃ :=
  let v := (orderedLabelCoordinateEquivFin (n + m)).symm i
  monomialIsospectralFiberCoordinate K F (polynomialTorCardLabel hF v.1, v.2)

/-- The polynomial differences of the two evaluations are exactly the
specialized coordinate equations of the ordered triple. -/
theorem monomialPolynomialCoordinateDifferences_eq :
    polynomialCoordinateDifferences K V F₃ (monomialOrderedInputEvaluationCoordinates K D E hD hE)
        (monomialOrderedOutputEvaluationCoordinates (n := n) (m := m) K F hF) =
      monomialOrderedTripleFiberEquations K D E F hD hE hF := by
  funext i
  unfold polynomialCoordinateDifferences monomialOrderedInputEvaluationCoordinates
    monomialOrderedOutputEvaluationCoordinates monomialOrderedTripleFiberEquations
  generalize (orderedLabelCoordinateEquivFin (n + m)).symm i = v
  rcases v with ⟨⟨j⟩, t⟩
  cases j using Fin.addCases with
  | left j =>
    simp only [orderedAppend_castAdd (i := ⟨j⟩)]
    rfl
  | right j =>
    simp only [orderedAppend_natAdd (j := ⟨j⟩)]
    rfl

end QtSelection.Geometry.Character
