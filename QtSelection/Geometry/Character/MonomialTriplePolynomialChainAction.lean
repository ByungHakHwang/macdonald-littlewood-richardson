import QtSelection.Geometry.Character.MonomialTriplePolynomialOperators
import QtSelection.Geometry.Character.MonomialTripleKoszulEquivariance
import QtSelection.Geometry.Character.PolynomialDifferenceGroundEquivariance
import QtSelection.Geometry.Character.WeightedKoszulChainTrace

/-!
# Transport of the polynomial action to the native monomial triple complex
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Punctual Koszul


attribute [local instance] monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

variable (K : Type) [Field K] [CharZero K] {n m : ℕ}
variable (s t : Kˣ) (g : OrderedMatchingPerm.{0} n m)
variable (D E F : YoungDiagram) (hD : D.card = n) (hE : E.card = m) (hF : F.card = n + m)
variable (hn : 0 < n) (hm : 0 < m)

local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K F
local notation "V" => F₁ ⊗[K] F₂
local notation "W" => V ⊗[K] F₃
local notation "a" => monomialOrderedInputEvaluationCoordinates K D E hD hE
local notation "b" => monomialOrderedOutputEvaluationCoordinates (n := n) (m := m) K F hF
local notation "c" => monomialOrderedTripleFiberEquations K D E F hD hE hF
local notation "hQ" => monomialPolynomialCoordinateDifferences_eq K D E F hD hE hF
local notation "σ" => monomialTriplePolynomialEquiv K s t g
local notation "ψA" => monomialTriplePolynomialInputEquiv K s t g D E hD hE
local notation "ψB" => monomialTriplePolynomialOutputEquiv K s t g F hF
local notation "π" => orderedTripleEquationPerm g
local notation "w" => fun i ↦ (monomialTriplePolynomialAxisWeight K (n := n) (m := m) s t i : K)
local notation "φ" => monomialTripleChartFibreRelabel K D E F hD hE hF g
local notation "ψ" => monomialTripleChartFibreScale K D E F s t
local notation "M" => monomialTripleFibreScaleMatrix K (n := n) (m := m) s t
local notation "U" => polynomialDifferenceWeightedChain K V F₃ a b σ ψA ψB π w
  (monomialTriplePolynomialEquiv_X K s t g)
  (monomialTriplePolynomialInputEquiv_eval K s t g D E hD hE)
  (monomialTriplePolynomialOutputEquiv_eval K s t g F hF)
local notation "α" => monomialTripleFibreKoszulRelabel K D E F hD hE hF hn hm g
local notation "β" => monomialTripleFibreKoszulScale K D E F hD hE hF hn hm s t

/-- Identifying the polynomial differences with the ordered triple equations
carries the simultaneous polynomial action to native relabelling and scaling. -/
theorem monomialTriplePolynomialDifferenceWeightedChain_transport :
    U ≫ eqToHom (congrArg (scalarComplex K) hQ) =
      eqToHom (congrArg (scalarComplex K) hQ) ≫ (α ≫ β) := by
  have hM : polynomialDifferenceWeightedMatrix (K := K) π w =
      M * ((orderedTripleChartKoszulPerm g)⁻¹).permMatrix K :=
    monomialTriplePolynomialWeightedMatrix_eq K s t g
  unfold polynomialDifferenceWeightedChain monomialTripleFibreKoszulRelabel monomialTripleFibreKoszulScale
  refine scalarComplexCoefficientMatrixEnd_transport_comp K W c φ ψ (orderedTripleChartKoszulPerm g)
    _ M _ hQ _ _ _ ?_ hM
  exact monomialTriplePolynomialCoefficients_eq_relabel_scale K s t g D E F hD hE hF

end QtSelection.Geometry.Character
