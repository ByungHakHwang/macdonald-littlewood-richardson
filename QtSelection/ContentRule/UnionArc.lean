import QtSelection.ContentRule.Readings
import QtSelection.LR.Horn.IndexSets
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Arcs in the union graph

An arc in the union graph through the monomial point of a triple is described by three
ideals over the formal power series in one variable. We also define the complements of
the three diagrams in rectangles with rows of equal length.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication

/-- The polynomials in `x` and `y` over the power series in `t`. -/
abbrev ArcPlane := MvPolynomial (Fin 2) (PowerSeries ℂ)

/-- The parameter `t` as a constant polynomial. -/
def arcParameter : ArcPlane := C PowerSeries.X

/-- A polynomial over `ℂ` as a polynomial over the power series. -/
def arcLift : MvPolynomial (Fin 2) ℂ →+* ArcPlane := MvPolynomial.map (PowerSeries.C (R := ℂ))

/-- The ideals `I r` form an arc in the union graph with the tangent vector `φ` at the
monomial point of the triple. Its general point is a disjoint union. -/
structure IsUnionArc (T : DiagramTriple) (φ : DiagramTangentFamily ℂ T.diagram)
    (I : Role → Ideal ArcPlane) : Prop where
  /-- The numbers of cells are additive. -/
  card : T.output.card = T.left.card + T.right.card
  /-- The standard monomials are independent in the quotients. -/
  independent : ∀ r, LinearIndependent (PowerSeries ℂ) fun c : (T.diagram r).cells ↦
    Ideal.Quotient.mk (I r) (X 0 ^ c.1.2 * X 1 ^ c.1.1)
  /-- The standard monomials span the quotients. -/
  span : ∀ r, Submodule.span (PowerSeries ℂ) (Set.range fun c : (T.diagram r).cells ↦
    Ideal.Quotient.mk (I r) (X 0 ^ c.1.2 * X 1 ^ c.1.1 : ArcPlane)) = ⊤
  /-- Modulo `t ^ 2`, the ideals are the first-order deformations given by `φ`. -/
  first : ∀ r (g : diagramIdeal ℂ (T.diagram r)) (q : MvPolynomial (Fin 2) ℂ),
    Ideal.Quotient.mk _ q = φ r g →
      arcLift g - arcParameter * arcLift q ∈ I r ⊔ Ideal.span {arcParameter ^ 2}
  /-- The two inputs are disjoint at the general point. -/
  coprime : ∃ N, arcParameter ^ N ∈ I .left ⊔ I .right
  /-- The output lies in the union of the inputs. -/
  mul_le : I .left * I .right ≤ I .output
  /-- The output contains the inputs. -/
  le_inf : I .output ≤ I .left ⊓ I .right

/-- The numbers of rows of the rectangles of the three diagrams. -/
def rectangleHeight (a b : ℕ) : Role → ℕ
  | .left => a
  | .right => b
  | .output => a + b

/-- The complements of the inputs in rectangles with `a` and `b` rows and of the output in
a rectangle with `a + b` rows, where all rows have length `d`. -/
def complementTriple (d a b : ℕ) (T : DiagramTriple) : DiagramTriple :=
  ⟨LR.Horn.rectangularComplement a d T.left, LR.Horn.rectangularComplement b d T.right,
    LR.Horn.rectangularComplement (a + b) d T.output⟩

end QtSelection.ContentRule
