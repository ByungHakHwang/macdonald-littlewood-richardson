import QtSelection.Geometry.Polygraph.PartialEliminationEquality
import QtSelection.Geometry.Polygraph.VerticalPolynomialQuotientBaseChange
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Flat.Localization

/-!
# Radicality of polynomial ideals on a scalar fraction fibre
-/

noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace QtSelection.Geometry.Polygraph

variable (V A : Type*) [CommRing V] [CommRing A] [Algebra V A]

local notation "F" => FractionRing V
local notation "B" => F ⊗[V] A

local instance genericRightAlgebra : Algebra A B := Algebra.TensorProduct.rightAlgebra

local notation "f" => algebraMap A B
local notation "pf" => Polynomial.mapRingHom f

/-- Extending coefficients to the scalar fraction field preserves radicality. -/
theorem polynomialIdeal_map_generic_isRadical (I : Ideal (Polynomial A)) (hI : I.IsRadical) :
    (I.map pf).IsRadical := by
  let D := nonZeroDivisors V
  let M := Algebra.algebraMapSubmonoid A D
  let : IsLocalization M B := IsLocalization.tensorRight F D
  let _ : Algebra (Polynomial A) (Polynomial B) := Polynomial.algebra A B
  let N := M.map Polynomial.C
  let : IsLocalization N (Polynomial B) := Polynomial.isLocalization M B
  have h := IsLocalization.map_radical N (Polynomial B) I
  rw [hI.radical] at h
  exact h.symm.le

/-- A polynomial ideal becomes radical on the generic fibre if a larger
radical ideal has the same bounded leading coefficients on that fibre. -/
theorem polynomialIdeal_map_generic_isRadical_of_elimination_le {J L : Ideal (Polynomial A)}
    (hJL : J ≤ L) (hL : L.IsRadical)
    (hElim : ∀ m, (partialEliminationIdeal L m).map f ≤ (partialEliminationIdeal J m).map f) :
    (J.map pf).IsRadical := by
  let : Module.Flat V F := IsLocalization.flat F (nonZeroDivisors V)
  let e := Algebra.TensorProduct.commRight V A F
  let : Module.Flat A B := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  have h : J.map pf = L.map pf := by
    apply polynomialIdeal_eq_of_partialEliminationIdeal_le (Ideal.map_mono hJL)
    intro m
    rw [partialEliminationIdeal_map_of_flat, partialEliminationIdeal_map_of_flat]
    exact hElim m
  rw [h]
  exact polynomialIdeal_map_generic_isRadical V A L hL

end QtSelection.Geometry.Polygraph
