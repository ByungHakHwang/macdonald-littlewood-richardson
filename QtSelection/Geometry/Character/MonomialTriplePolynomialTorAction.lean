import QtSelection.Geometry.Character.MonomialTriplePolynomialOperators
import QtSelection.Geometry.Character.PolynomialDifferenceTorAction

/-!
# The polynomial Tor action for the monomial triple
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Punctual Replication Koszul


variable (K : Type) [Field K] {n m : ℕ} (D E F : YoungDiagram)
  (hD : D.card = n) (hE : E.card = m) (hF : F.card = n + m)
  (s t : Kˣ) (g : OrderedMatchingPerm.{0} n m)

local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K F
local notation "V" => F₁ ⊗[K] F₂
local notation "P" => MvPolynomial (Fin (2 * (n + m))) K

attribute [local instance] monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

local notation "a" => monomialOrderedInputEvaluationCoordinates K D E hD hE
local notation "b" => monomialOrderedOutputEvaluationCoordinates (n := n) (m := m) K F hF
local notation "σ" => monomialTriplePolynomialEquiv K s t g
local notation "ψA" => monomialTriplePolynomialInputEquiv K s t g D E hD hE
local notation "ψB" => monomialTriplePolynomialOutputEquiv K s t g F hF
local notation "hA" => monomialTriplePolynomialInputEquiv_eval K s t g D E hD hE
local notation "hB" => monomialTriplePolynomialOutputEquiv_eval K s t g F hF

/-- The native polynomial Tor action of simultaneous block relabelling and
plane scaling on the three monomial fibres. -/
def monomialTriplePolynomialTorAction (d : ℕ) :
    (ModuleCat.restrictScalars (algebraMap K P)).obj
      (((Tor (ModuleCat P) d).obj (polynomialEvaluationModule K V a)).obj
        (polynomialEvaluationModule K F₃ b)) ⟶
    (ModuleCat.restrictScalars (algebraMap K P)).obj
      (((Tor (ModuleCat P) d).obj (polynomialEvaluationModule K V a)).obj
        (polynomialEvaluationModule K F₃ b)) :=
  polynomialEvaluationsTorAction K V F₃ a b σ ψA ψB hA hB d

end QtSelection.Geometry.Character
