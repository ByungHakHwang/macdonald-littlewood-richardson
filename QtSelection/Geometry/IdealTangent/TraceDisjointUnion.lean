import QtSelection.Geometry.IdealTangent.DisjointUnion
import QtSelection.Geometry.MonomialTangent.SymplecticReduction

/-!
# Additivity of trace on disjoint affine families

For actual dual-number points over two disjoint special fibres, Chinese
remainder bases make the trace pairing on the union the sum of the two
component pairings.
-/

noncomputable section

namespace QtSelection.Geometry.SymplecticReduction

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

end QtSelection.Geometry.SymplecticReduction

namespace QtSelection.Geometry.AffineFamily

open SymplecticReduction TrivSqZeroExt MvPolynomial

variable {K σ ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {n m : ℕ} {F : AffineFamily σ K n} {G : AffineFamily σ K m}

local notation "LiftQ" H => MvPolynomial σ (DualNumber K) ⧸ AffineFamily.ideal (Subtype.val H)

/-- The first-order multiplication matrices for the two coordinates in a plane. -/
def coordinateDerivatives (v w : σ) (H : F.TangentFibre)
    (b : Module.Basis ι (DualNumber K) (LiftQ H)) : Matrix ι ι K × Matrix ι ι K :=
  ((Algebra.leftMulMatrix b (Ideal.Quotient.mk _ (X v))).map snd,
    (Algebra.leftMulMatrix b (Ideal.Quotient.mk _ (X w))).map snd)

/-- Evaluate the matrix trace pairing on two first-order affine points in
specified lifted bases. -/
def tangentFrameTrace (v w : σ) (H H' : F.TangentFibre)
    (b : Module.Basis ι (DualNumber K) (LiftQ H))
    (b' : Module.Basis ι (DualNumber K) (LiftQ H')) : K :=
  traceForm (coordinateDerivatives v w H b) (coordinateDerivatives v w H' b')

end QtSelection.Geometry.AffineFamily
