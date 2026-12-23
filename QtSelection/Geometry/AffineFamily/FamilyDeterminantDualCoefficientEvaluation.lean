import QtSelection.Geometry.AffineFamily.FamilyDeterminantDualCoefficient

/-!
# Polynomial evaluation in the classified determinant dual
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily


variable {σ S R T : Type*} [CommRing S] [CommRing R] [CommRing T]
  [Algebra S R] [Algebra S T] [Algebra R T] {n : ℕ}
  (Q : AffineFamily σ R n) (Q' : AffineFamily σ T n)
  (hQ : Q.baseChange (algebraMap R T) = Q')

local notation "A" => ⋀[R]^n (MvPolynomial σ R ⧸ Q.ideal)

/-- The dual coefficient change carries polynomial wedge evaluation to
the ordinary scalar extension of the evaluated coefficient. -/
theorem familyDeterminantDualCoefficientEquiv_eval_polynomial
    (hs : (algebraMap R T).comp (algebraMap S R) = algebraMap S T)
    (l : Module.Dual R (A)) (v : Fin n → MvPolynomial σ S) :
    familyDeterminantDualCoefficientEquiv Q Q' hQ ((1 : T) ⊗ₜ[R] l)
      (exteriorPower.ιMulti T n (fun i ↦ Ideal.Quotient.mk Q'.ideal
        (MvPolynomial.map (algebraMap S T) (v i)))) =
    algebraMap R T (l (exteriorPower.ιMulti R n (fun i ↦ Ideal.Quotient.mk Q.ideal
      (MvPolynomial.map (algebraMap S R) (v i))))) := by
  let x := exteriorPower.ιMulti R n (fun i ↦ Ideal.Quotient.mk Q.ideal
    (MvPolynomial.map (algebraMap S R) (v i)))
  let h := familyDeterminantCoefficientMapOfEq_isBaseChange Q Q' hQ
  have hx := familyDeterminantCoefficientMapOfEq_ιMulti_polynomial Q Q' hQ
    (fun i ↦ MvPolynomial.map (algebraMap S R) (v i))
  simp only [MvPolynomial.map_map, hs] at hx
  exact (congrArg (fun f : Module.Dual T _ ↦ f _) (familyDeterminantDualCoefficientEquiv_one_tmul Q Q' hQ l)).trans
    ((congrArg (h.toDual l) hx.symm).trans (h.toDual_comp_apply l x))

end QtSelection.Geometry.AffineFamily
