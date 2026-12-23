import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedProjectiveComplex
import QtSelection.Algebra.SplitProjectiveComplex
import QtSelection.Algebra.ExteriorDualProjective

/-!
# The adapted cotangent determinant over any coefficient ring
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.NestedCommutator

open MonomialChart QuadraticChart QtSelection.Algebra

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "Par" => linePreserving (R := R) (ι := ι)
local notation "KerMoment" => LinearMap.ker (lineMoment P.x P.y)
local notation "ImgMoment" => LinearMap.ker (canonicalLineMomentTest P)
local notation "Slice" => AdaptedDirectionSlice P
local notation "Small" => (Plane (R := R) ⧸ P.smallerPoint.toOperators.ideal)
local notation "Vec" => (Option ι → R)
local notation "ParSize" => Fintype.card ((Option ι × ι) ⊕ Unit)
local notation "SmallSize" => Fintype.card ι
local notation "LargeSize" => (1 + Fintype.card ι)
local notation "TopDegree" => (2 * (1 + Fintype.card ι))

local instance canonicalProjectiveMomentKernelGroup : AddCommGroup ↥KerMoment := (KerMoment).addCommGroup
local instance canonicalProjectiveTestKernelGroup : AddCommGroup ↥ImgMoment := (ImgMoment).addCommGroup
local instance canonicalProjectiveSliceGroup : AddCommGroup ↥Slice := (Slice).addCommGroup
local instance canonicalProjectiveFramedGroup : AddCommGroup (FramedDirections P) :=
  inferInstanceAs (AddCommGroup (↥KerMoment × Vec))

omit [DecidableEq ι] in
theorem parabolic_card_ge_large : LargeSize ≤ ParSize := by
  let f : ι → Option ι × ι := fun i ↦ (none, i)
  have h := Fintype.card_le_of_injective f (fun _ _ he ↦ congrArg Prod.snd he)
  rw [Fintype.card_sum, Fintype.card_unit]
  omega

def canonicalParabolicBasis : Basis (Fin ParSize) R Par :=
  (linePreservingBasis (R := R) (ι := ι)).reindex (Fintype.equivFin _)

def canonicalFramingBasis : Basis (Fin LargeSize) R Vec :=
  (Pi.basisFun R (Option ι)).reindex ((Fintype.equivFin _).trans (finCongr (by simp [Nat.add_comm])))

def canonicalSmallBasis : Basis (Fin SmallSize) R Small :=
  P.smallerPoint.toOperators.quotientBasis.reindex (Fintype.equivFin _)

/-- The tangent determinant in the adapted complex over an arbitrary
commutative ring, using finite projectivity of the moving terms. -/
def adaptedTangentDeterminantProjective :
    ⋀[R]^TopDegree Slice ≃ₗ[R] (⋀[R]^LargeSize Vec) ⊗[R] (⋀[R]^SmallSize (Dual R Small)) := by
  let _ : Module.Finite R KerMoment := (adaptedMomentKernel_finite_projective P).1
  let _ : Module.Projective R KerMoment := (adaptedMomentKernel_finite_projective P).2
  let _ : Module.Finite R ImgMoment := (canonicalTestKernel_finite_projective P).1
  let _ : Module.Projective R ImgMoment := (canonicalTestKernel_finite_projective P).2
  let _ : Module.Finite R Slice := (adaptedSlice_finite_projective P).1
  let _ : Module.Projective R Slice := (adaptedSlice_finite_projective P).2
  have hi (x : PrimeSpectrum R) : Module.rankAtStalk (R := R) ImgMoment x = ParSize - LargeSize := by
    simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).1
  have hk (x : PrimeSpectrum R) : Module.rankAtStalk (R := R) KerMoment x = ParSize + LargeSize := by
    simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).2.1
  have hh (x : PrimeSpectrum R) : Module.rankAtStalk (R := R) Slice x = TopDegree := by
    simpa only [Nat.add_comm] using (adaptedComplex_rankAtStalk P x).2.2
  have hcard := parabolic_card_ge_large (ι := ι)
  exact splitProjectiveComplexDeterminant canonicalParabolicBasis canonicalFramingBasis (canonicalSmallBasis P)
    hk hi hh (by omega) (by omega) (by omega)
    (adaptedMomentSplitEquiv P) (adaptedTestSplitEquiv P) (adaptedGaugeSplitEquiv P)

/-- The determinant of the cotangent slice is the dual of the actual
residual quotient kernel, over an arbitrary commutative coefficient ring. -/
def adaptedCotangentDeterminantProjective :
    ⋀[R]^TopDegree (Module.Dual R Slice) ≃ₗ[R] Module.Dual R (AdaptedResidualLine P) := by
  let _ : Module.Finite R Slice := (adaptedSlice_finite_projective P).1
  let _ : Module.Projective R Slice := (adaptedSlice_finite_projective P).2
  let bL := (Basis.singleton (Fin 1) R).map (adaptedResidualLineEquivScalar P).symm
  let residual := splitQuotientLineEquiv bL (canonicalSmallBasis P) (adaptedResidualSplitEquiv P)
  exact (exteriorDualEquivOfFiniteProjective R Slice TopDegree).trans
    (((adaptedTangentDeterminantProjective P).trans residual).symm.dualMap)

end QtSelection.Geometry.NestedCommutator
