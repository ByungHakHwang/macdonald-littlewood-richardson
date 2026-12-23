import QtSelection.Geometry.CycleForm.DisjointUnion
import QtSelection.Geometry.MonomialChart.Representable.CycleForm

/-!
# The universal characteristic form on a chart of a disjoint union
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable.MatrixPoint

open QuadraticChart (PlaneVar)
open CycleForm

variable {ι κ τ R : Type*} [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ} {z : τ → ℕ × ℕ}

/-- The characteristic form of any prescribed basis of the union ideal is
the product of the forms of the two input chart points. -/
theorem cycleForm_of_disjointUnion (P : MatrixPoint R w) (Q : MatrixPoint R v)
    (U : MatrixPoint R z) (h : IsCoprime P.toOperators.ideal Q.toOperators.ideal)
    (hU : U.toOperators.ideal = P.toOperators.ideal ⊓ Q.toOperators.ideal) :
    U.cycleForm = P.cycleForm * Q.cycleForm := by
  rw [U.cycleForm_eq_quotient, P.cycleForm_eq_quotient, Q.cycleForm_eq_quotient]
  let e := Ideal.quotientEquivAlgOfEq R hU
  let B := U.toOperators.quotientBasis
  let x : MvPolynomial PlaneVar R := MvPolynomial.X .x
  let y : MvPolynomial PlaneVar R := MvPolynomial.X .y
  have hTransport := formOfAlgebra_mapEquiv e B
    (Ideal.Quotient.mk U.toOperators.ideal x) (Ideal.Quotient.mk U.toOperators.ideal y)
  change formOfAlgebra (B.map e.toLinearEquiv)
      (Ideal.Quotient.mk (P.toOperators.ideal ⊓ Q.toOperators.ideal) x)
      (Ideal.Quotient.mk (P.toOperators.ideal ⊓ Q.toOperators.ideal) y) =
    formOfAlgebra B (Ideal.Quotient.mk U.toOperators.ideal x)
      (Ideal.Quotient.mk U.toOperators.ideal y) at hTransport
  rw [← hTransport]
  exact formOfAlgebra_disjointUnion P.toOperators.ideal Q.toOperators.ideal h
    P.toOperators.quotientBasis Q.toOperators.quotientBasis (B.map e.toLinearEquiv) x y

end QtSelection.Geometry.MonomialChart.Representable.MatrixPoint
