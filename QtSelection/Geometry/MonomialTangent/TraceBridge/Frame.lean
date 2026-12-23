import QtSelection.Geometry.IdealTangent.DisjointUnion
import QtSelection.Geometry.MonomialTangent.TraceBridge.Family

/-!
# Quotient frames for monomial-chart matrix directions

The specified monomial frames compute the coordinate matrices of a chart.
Specialisation in any compatible pair of frames computes coefficient reduction
entry by entry.
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

open TrivSqZeroExt

variable {σ K ι : Type*} [Field K] [Fintype ι] {n : ℕ}
variable {F : AffineFamily σ K n}

local notation "A" => MvPolynomial σ K
local notation "Aε" => MvPolynomial σ (DualNumber K)

/-- A basis compatible with the special fibre gives coefficientwise reduction
of quotient coordinates. -/
theorem tangentQuotientReduction_repr (H : F.TangentFibre)
    (bε : Module.Basis ι (DualNumber K) (Aε ⧸ H.val.ideal))
    (b : Module.Basis ι K (A ⧸ F.ideal)) (hb : ∀ i, tangentQuotientReduction H (bε i) = b i)
    (q : Aε ⧸ H.val.ideal) (i : ι) :
    (bε.repr q i).fst = b.repr (tangentQuotientReduction H q) i := by
  classical
  let ρ := tangentQuotientReduction H
  have hsmul (r : DualNumber K) (z : Aε ⧸ H.val.ideal) : ρ (r • z) = r.fst • ρ z := by
    calc
      ρ (r • z) = ρ (algebraMap (DualNumber K) (Aε ⧸ H.val.ideal) r * z) :=
        congrArg ρ (Algebra.smul_def r z)
      _ = algebraMap K (A ⧸ F.ideal) r.fst * ρ z := by
        rw [map_mul]
        change ρ (Ideal.Quotient.mk H.val.ideal (MvPolynomial.C r)) * ρ z = _
        rw [show ρ (Ideal.Quotient.mk H.val.ideal (MvPolynomial.C r)) = _ from
          tangentQuotientReduction_mk H _, MvPolynomial.map_C]
        rfl
      _ = _ := (Algebra.smul_def r.fst (ρ z)).symm
  have hs := congrArg ρ (bε.sum_repr q)
  change ρ (∑ j, bε.repr q j • bε j) = ρ q at hs
  simp only [map_sum, hsmul, show ∀ i, ρ (bε i) = b i from hb] at hs
  change (bε.repr q i).fst = b.repr (ρ q) i
  rw [← hs, map_sum]
  simp [Finsupp.single_apply]

end QtSelection.Geometry.AffineFamily

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial TrivSqZeroExt MonomialChart
open QuadraticChart (Plane PlaneVar)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → ℕ × ℕ}

private theorem toMatrix_chartIdeal_action {R : Type*} [CommRing R]
    (I : ChartIdeal R E) (p : Plane (R := R)) :
    LinearMap.toMatrix' (I.action (Pi.basisFun R ι) p) =
      Algebra.leftMulMatrix I.basis (Ideal.Quotient.mk I.val p) := by
  let B := Pi.basisFun R ι
  let e := I.basisEquiv B
  have hcoord (q : Plane (R := R) ⧸ I.val) : B.repr (e q) = I.basis.repr q := by
    have h : B.repr.toLinearMap.comp e.toLinearMap = I.basis.repr.toLinearMap := by
      apply I.basis.ext
      intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, show e (I.basis i) = B i from
        I.basisEquiv_apply B i, Module.Basis.repr_self]
    exact congrArg (fun f : (Plane (R := R) ⧸ I.val) →ₗ[R] ι →₀ R ↦ f q) h
  rw [← LinearMap.toMatrix_eq_toMatrix']
  ext i j
  rw [LinearMap.toMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, ChartIdeal.action_apply]
  change B.repr (e (Ideal.Quotient.mk I.val p * e.symm (B j))) i = _
  rw [hcoord, show e.symm (B j) = I.basis j from e.symm_apply_eq.mpr (I.basisEquiv_apply B j).symm]

variable {K : Type*} [Field K] {n : ℕ}
variable (F : AffineFamily PlaneVar K n) (hF : HasMonomialBasis E F.ideal) (G : F.TangentFibre)

/-- The monomial frame of a special fibre. -/
def monomialFrame : Module.Basis ι K (Plane (R := K) ⧸ F.ideal) :=
  ChartIdeal.basis (⟨F.ideal, hF⟩ : ChartIdeal K E)

/-- The frame determined by the same monomials on the first-order lift. -/
def liftedMonomialFrame : Module.Basis ι (DualNumber K) (Plane (R := DualNumber K) ⧸ G.val.ideal) :=
  ChartIdeal.basis (⟨G.val.ideal, F.tangentFibre_hasMonomialBasis hF G⟩ : ChartIdeal (DualNumber K) E)

omit [DecidableEq ι] in
/-- The lifted monomial frame reduces to the specified special-fibre frame. -/
theorem tangentQuotientReduction_liftedMonomialFrame (i : ι) :
    AffineFamily.tangentQuotientReduction G (liftedMonomialFrame F hF G i) = monomialFrame F hF i := by
  rw [liftedMonomialFrame, monomialFrame, ChartIdeal.basis_apply, ChartIdeal.basis_apply,
    AffineFamily.tangentQuotientReduction_mk]
  simp [word]

/-- The first coordinate matrix of the chart is multiplication by `x` in the
lifted monomial frame. -/
theorem liftedTangentMatrixPoint_x_eq_leftMulMatrix :
    (liftedTangentMatrixPoint F hF G).x =
      Algebra.leftMulMatrix (liftedMonomialFrame F hF G) (Ideal.Quotient.mk _ (X .x)) := by
  exact toMatrix_chartIdeal_action (⟨G.val.ideal, F.tangentFibre_hasMonomialBasis hF G⟩ :
    ChartIdeal (DualNumber K) E) (X .x)

/-- The second coordinate matrix of the chart is multiplication by `y` in the
lifted monomial frame. -/
theorem liftedTangentMatrixPoint_y_eq_leftMulMatrix :
    (liftedTangentMatrixPoint F hF G).y =
      Algebra.leftMulMatrix (liftedMonomialFrame F hF G) (Ideal.Quotient.mk _ (X .y)) := by
  exact toMatrix_chartIdeal_action (⟨G.val.ideal, F.tangentFibre_hasMonomialBasis hF G⟩ :
    ChartIdeal (DualNumber K) E) (X .y)

/-- Reading the chart direction gives the first-order parts of the two
multiplication matrices in the lifted monomial frame. -/
theorem chartMatrixDirection_liftedMonomialFrame :
    chartMatrixDirection (liftedTangentMatrixPoint F hF G) =
      ((Algebra.leftMulMatrix (liftedMonomialFrame F hF G)
          (Ideal.Quotient.mk _ (X .x))).map TrivSqZeroExt.snd,
       (Algebra.leftMulMatrix (liftedMonomialFrame F hF G)
          (Ideal.Quotient.mk _ (X .y))).map TrivSqZeroExt.snd) := by
  rw [chartMatrixDirection, liftedTangentMatrixPoint_x_eq_leftMulMatrix,
    liftedTangentMatrixPoint_y_eq_leftMulMatrix]

end QtSelection.Geometry.TraceBridge
