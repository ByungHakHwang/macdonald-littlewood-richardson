import QtSelection.Geometry.AffineFamily.InvariantLineChart
import QtSelection.Geometry.AffineFamily.InvariantResidualVector

/-!
# The actual residual functor on the invariant-line charts
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.AffineFamily

variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {n : ℕ}
  (G : AffineFamily σ R (n + 1))
  (b : Module.Basis ι R (MvPolynomial σ R ⧸ G.ideal))
  (T : Type*) [CommRing T] [Algebra R T] (j : ι)

local notation "GT" => G.baseChange (algebraMap R T)
local notation "AT" => MvPolynomial σ T ⧸ AffineFamily.ideal (GT)
local notation "B" => residualSublineChartBasis G b T
local notation "U" => residualSublineShiftMatrix G (fun _ ↦ 0) b

/-- The distinguished coordinate in the actual larger family after
coefficient extension. -/
def invariantResidualCoordinate : AT →ₗ[T] T :=
  (LinearMap.proj j).comp (B).equivFun.toLinearMap

local notation "ℓ" => invariantResidualCoordinate G b T j

/-- Matrix coefficients on the chart are exactly multiplication by the
actual plane coordinates in the larger family. -/
def invariantResidualChartSolutionEquiv :
    NormalizedInvariantResidualVector (GT) (ℓ) ≃ InvariantLineChartSolution (U) j T := by
  apply (B).equivFun.subtypeEquiv
  intro v
  have hAction (s : σ) (i : ι) :
      (B).equivFun (Ideal.Quotient.mk (AffineFamily.ideal (GT)) (X s) * v) i =
        ∑ k, algebraMap R T ((U) s i k) * (B).equivFun v k := by
    simpa only [map_zero, C_0, sub_zero] using
      residualSublineChartBasis_shift_mul_coordinates G (fun _ ↦ 0) b T v s i
  change ((B).equivFun v j = 1 ∧ ∀ s : σ,
      Ideal.Quotient.mk (AffineFamily.ideal (GT)) (X s) * v =
        (B).equivFun (Ideal.Quotient.mk (AffineFamily.ideal (GT)) (X s) * v) j • v) ↔ _
  constructor
  · rintro ⟨h, hv⟩
    refine ⟨h, fun s i ↦ ?_⟩
    change (∑ k, algebraMap R T ((U) s i k) * (B).equivFun v k) =
      (∑ k, algebraMap R T ((U) s j k) * (B).equivFun v k) * (B).equivFun v i
    have h := congrArg (fun z : AT ↦ (B).equivFun z i) (hv s)
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, hAction] using h
  · rintro ⟨h, hv⟩
    refine ⟨h, fun s ↦ (B).equivFun.injective ?_⟩
    funext i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hAction, hAction]
    exact hv s i

/-- The split coordinate locus of the actual smaller-family functor is
represented by the ring of explicit invariant-line equations. -/
def invariantResidualChartPointEquiv :
    {F : ContainedSubfamily (GT) //
      Function.Bijective ((ℓ).comp (containmentKernel F.val (GT) F.property).subtype)} ≃
      (InvariantLineChartRing (U) j →ₐ[R] T) :=
  (invariantResidualVectorEquiv (GT) (ℓ)).trans
    ((invariantResidualChartSolutionEquiv G b T j).trans (invariantLineChartPointEquiv (U) j T))

end QtSelection.Geometry.AffineFamily
