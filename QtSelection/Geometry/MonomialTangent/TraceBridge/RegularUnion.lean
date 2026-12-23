import QtSelection.Geometry.IdealTangent.TraceFrameChange
import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularBlocks
import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularOverlap

/-!
# The signed regular trace form on the disjoint-union graph

The multiplication matrices of an embedded disjoint union split in a Chinese
remainder frame. Independence of frames upgrades this to equality of regular
forms for any three chart presentations of the union.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Operators

open QuadraticChart (Plane)

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable [Fintype ι] [DecidableEq ι] {B : Module.Basis ι R V} {w : ι → ℕ × ℕ}

/-- The matrix action of a chart is the regular multiplication matrix of its
quotient in the prescribed monomial basis. -/
theorem leftMulMatrix_quotientBasis_eq_toMatrix (D : Operators B w) (p : Plane (R := R)) :
    Algebra.leftMulMatrix D.quotientBasis (Ideal.Quotient.mk D.ideal p) =
      LinearMap.toMatrix B B (D.evaluate p) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, LinearMap.toMatrix_apply]
  change B.repr (D.quotientEquiv (Ideal.Quotient.mk D.ideal p * D.quotientBasis j)) i = _
  rw [D.quotientEquiv_mul, D.quotientAction_mk,
    show D.quotientEquiv (D.quotientBasis j) = B j from by
      simp [Operators.quotientBasis]]

end QtSelection.Geometry.MonomialChart.Operators

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial MonomialChart MonomialChart.Representable
open QuadraticChart (Plane PlaneVar)

variable (S : Type*) {R A : Type*} [CommRing S] [CommRing R] [CommRing A]
variable [Algebra S R] [Algebra R A]
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype τ] [DecidableEq τ]

/-- A common change of frame leaves the trace of the two multiplication
differentials unchanged. -/
theorem kaehlerTwoForm_leftMulMatrix_eq_of_frames
    (b : Module.Basis ι R A) (c : Module.Basis κ R A) (x y : A) :
    kaehlerTwoForm S (Algebra.leftMulMatrix b x) (Algebra.leftMulMatrix b y) =
      kaehlerTwoForm S (Algebra.leftMulMatrix c x) (Algebra.leftMulMatrix c y) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · let _ := Module.subsingleton R (⋀[R]^2 (KaehlerDifferential S R))
    exact Subsingleton.elim _ _
  let e : ι ≃ κ := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c))
  have hReindex (a : A) : Algebra.leftMulMatrix (b.reindex e) a =
      Matrix.reindex e e (Algebra.leftMulMatrix b a) := by
    ext i j
    simp [Algebra.leftMulMatrix_eq_repr_mul, Matrix.reindex]
  have hR' : kaehlerTwoForm S (Algebra.leftMulMatrix (b.reindex e) x)
      (Algebra.leftMulMatrix (b.reindex e) y) =
        kaehlerTwoForm S (Algebra.leftMulMatrix b x) (Algebra.leftMulMatrix b y) := by
    rw [hReindex, hReindex, kaehlerTwoForm_reindex]
  obtain ⟨U, hU⟩ := exists_leftMulMatrix_conjugacy (b.reindex e) c
  rw [← hR', hU x, hU y]
  exact (kaehlerTwoForm_conj S U _ _ ((Commute.all x y).map (Algebra.leftMulMatrix (b.reindex e)))).symm

/-- The regular trace two-form of the quotient of a disjoint union adds the
two component forms, in arbitrary frames. -/
theorem kaehlerTwoForm_quotient_disjointUnion (I J L : Ideal A) (h : IsCoprime I J)
    (hL : L = I ⊓ J) (bI : Module.Basis ι R (A ⧸ I)) (bJ : Module.Basis κ R (A ⧸ J))
    (bL : Module.Basis τ R (A ⧸ L)) (a b : A) :
    kaehlerTwoForm S (Algebra.leftMulMatrix bL (Ideal.Quotient.mk L a))
      (Algebra.leftMulMatrix bL (Ideal.Quotient.mk L b)) =
        kaehlerTwoForm S (Algebra.leftMulMatrix bI (Ideal.Quotient.mk I a))
          (Algebra.leftMulMatrix bI (Ideal.Quotient.mk I b)) +
        kaehlerTwoForm S (Algebra.leftMulMatrix bJ (Ideal.Quotient.mk J a))
          (Algebra.leftMulMatrix bJ (Ideal.Quotient.mk J b)) := by
  subst L
  rw [kaehlerTwoForm_leftMulMatrix_eq_of_frames S bL (disjointUnionBasis h bI bJ)]
  exact kaehlerTwoForm_leftMulMatrix_disjointUnionBasis S h bI bJ a b

variable {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ} {u : τ → ℕ × ℕ}

private theorem pointOfHom_regularTrace_eq_quotient {ξ : Type*} [Fintype ξ] [DecidableEq ξ]
    {exponents : ξ → ℕ × ℕ} (f : CoordinateRing S exponents →ₐ[S] R) :
    pullbackRegularChartTraceForm f =
      kaehlerTwoForm S
        (Algebra.leftMulMatrix (pointOfHom f).toOperators.quotientBasis (Ideal.Quotient.mk _ (X .x)))
        (Algebra.leftMulMatrix (pointOfHom f).toOperators.quotientBasis (Ideal.Quotient.mk _ (X .y))) := by
  rw [pullbackRegularChartTraceForm_eq, Operators.leftMulMatrix_quotientBasis_eq_toMatrix,
    Operators.leftMulMatrix_quotientBasis_eq_toMatrix, Operators.evaluate_x, Operators.evaluate_y]
  simp only [LinearMap.toMatrix_eq_toMatrix', MatrixPoint.toOperators]
  exact congrArg₂ (kaehlerTwoForm S)
    (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).symm
    (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).symm

/-- Pulling the signed regular trace form to the actual disjoint-union graph
of chart families gives zero over any coefficient algebra. -/
theorem pullbackRegularChartTraceForm_disjointUnion
    (f : CoordinateRing S w →ₐ[S] R) (g : CoordinateRing S v →ₐ[S] R)
    (k : CoordinateRing S u →ₐ[S] R)
    (h : IsCoprime (pointOfHom f).toOperators.ideal (pointOfHom g).toOperators.ideal)
    (hk : (pointOfHom k).toOperators.ideal =
      (pointOfHom f).toOperators.ideal ⊓ (pointOfHom g).toOperators.ideal) :
    pullbackRegularChartTraceForm k =
      pullbackRegularChartTraceForm f + pullbackRegularChartTraceForm g := by
  rw [pointOfHom_regularTrace_eq_quotient, pointOfHom_regularTrace_eq_quotient,
    pointOfHom_regularTrace_eq_quotient]
  exact kaehlerTwoForm_quotient_disjointUnion S _ _ _ h hk _ _ _
    (X (R := R) PlaneVar.x) (X (R := R) PlaneVar.y)

/-- The signed pullback vanishes for every coefficient-algebra point of the
embedded disjoint-union graph. -/
theorem signed_pullbackRegularChartTraceForm_disjointUnion_eq_zero
    (f : CoordinateRing S w →ₐ[S] R) (g : CoordinateRing S v →ₐ[S] R)
    (k : CoordinateRing S u →ₐ[S] R)
    (h : IsCoprime (pointOfHom f).toOperators.ideal (pointOfHom g).toOperators.ideal)
    (hk : (pointOfHom k).toOperators.ideal =
      (pointOfHom f).toOperators.ideal ⊓ (pointOfHom g).toOperators.ideal) :
    pullbackRegularChartTraceForm f + pullbackRegularChartTraceForm g -
      pullbackRegularChartTraceForm k = 0 :=
  sub_eq_zero.mpr (pullbackRegularChartTraceForm_disjointUnion S f g k h hk).symm

end QtSelection.Geometry.TraceBridge
