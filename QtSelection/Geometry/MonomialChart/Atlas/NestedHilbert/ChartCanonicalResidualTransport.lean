import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalResidualCoefficient

/-!
# Coefficient transport on the actual embedded residual kernel
-/

noncomputable section

namespace QtSelection.Geometry.NestedCommutator

open MonomialChart MonomialChart.Representable QuadraticChart

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint A e)
  (hPQ : Q = P.map (algebraMap R A))
  {n m : ℕ} {F : AffineFamily PlaneVar R n} {G : AffineFamily PlaneVar R m}
  {F' : AffineFamily PlaneVar A n} {G' : AffineFamily PlaneVar A m}
  (h : G.ideal ≤ F.ideal) (h' : G'.ideal ≤ F'.ideal)
  (hF : F.baseChange (algebraMap R A) = F') (hG : G.baseChange (algebraMap R A) = G')

include hPQ in
/-- Taking adapted coordinates of a vector in the actual residual kernel
commutes with coefficient change, including the equality identifying the
adapted point in the new coefficients. The comparisons and the coefficient map are
variables, so the kernel compares them as whole maps at each use. -/
theorem adaptedResidualLineEquivFamily_symm_coefficient
    (hBig : P.largerPoint.toOperators.ideal = G.ideal)
    (hSmall : P.smallerPoint.toOperators.ideal = F.ideal)
    (hBig' : Q.largerPoint.toOperators.ideal = G'.ideal)
    (hSmall' : Q.smallerPoint.toOperators.ideal = F'.ideal)
    {e₀ : AdaptedResidualLine P ≃ₗ[R] AffineFamily.containmentKernel F G h}
    (he₀ : e₀ = adaptedResidualLineEquivFamily P F G h hBig hSmall)
    {e₁ : AdaptedResidualLine Q ≃ₗ[A] AffineFamily.containmentKernel F' G' h'}
    (he₁ : e₁ = adaptedResidualLineEquivFamily Q F' G' h' hBig' hSmall')
    {u : AffineFamily.containmentKernel F G h →ₗ[R] AffineFamily.containmentKernel F' G' h'}
    (hu : u = AffineFamily.containmentKernelCoefficientMapOfEq h h' hF hG)
    (y : AffineFamily.containmentKernel F G h) :
    HEq (e₁.symm (u y)) (adaptedResidualLineCoefficientMap (S := A) P (e₀.symm y)) := by
  subst hPQ
  refine heq_of_eq (e₁.injective ?_)
  have hEval : e₁ (adaptedResidualLineCoefficientMap (S := A) P (e₀.symm y)) =
      u (e₀ (e₀.symm y)) := by
    subst he₀ he₁ hu
    exact adaptedResidualLineEquivFamily_coefficient P h h' hF hG hBig hSmall hBig' hSmall' _
  rw [e₁.apply_symm_apply, hEval, e₀.apply_symm_apply]

end QtSelection.Geometry.NestedCommutator
