import QtSelection.Geometry.Column.SplittingCurvilinearCycle

/-!
# The plane ideal of an actual curvilinear column chart
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Representable MonomialChart.Atlas QuadraticChart

universe u

variable {R : Type*} [CommRing R]

/-- Regard a one-variable polynomial as a polynomial in the vertical coordinate. -/
def planeVerticalPolynomial : R[X] →ₐ[R] Plane (R := R) :=
  Polynomial.aeval (MvPolynomial.X PlaneVar.y)

/-- Eliminate the horizontal coordinate by setting it to `a(y)`. -/
def planeHorizontalSubstitution (a : R[X]) : Plane (R := R) →ₐ[R] R[X] :=
  MvPolynomial.aeval fun | .x => a | .y => Polynomial.X

/-- The plane ideal for the equations `x = a(y)` and `P(y) = 0`. -/
def curvilinearPlaneIdeal (a P : R[X]) : Ideal (Plane (R := R)) :=
  Ideal.span {MvPolynomial.X PlaneVar.x - planeVerticalPolynomial a, planeVerticalPolynomial P}

/-- Plane ideal membership is univariate divisibility after substitution. -/
theorem mem_curvilinearPlaneIdeal_iff (a P : R[X]) (f : Plane (R := R)) :
    f ∈ curvilinearPlaneIdeal a P ↔ P ∣ planeHorizontalSubstitution a f := by
  let e := planeHorizontalSubstitution a
  let y := planeVerticalPolynomial (R := R)
  let I := curvilinearPlaneIdeal a P
  have hXY : e.comp y = AlgHom.id R R[X] := by
    apply Polynomial.algHom_ext
    simp [e, y, planeHorizontalSubstitution, planeVerticalPolynomial]
  have hEq (p : R[X]) : e (y p) = p := DFunLike.congr_fun hXY p
  change f ∈ I ↔ P ∣ e f
  rw [← Ideal.mem_span_singleton]
  constructor
  · intro hf
    suffices h : I ≤ (Ideal.span {P}).comap e.toRingHom from h hf
    apply Ideal.span_le.mpr
    rintro _ (rfl | hp)
    · change e (MvPolynomial.X PlaneVar.x - y a) ∈ (Ideal.span {P} : Ideal R[X])
      rw [map_sub, hEq, show e (MvPolynomial.X PlaneVar.x) = a from MvPolynomial.aeval_X .., sub_self]
      exact (Ideal.span {P}).zero_mem
    · obtain rfl := Set.mem_singleton_iff.mp hp
      change e (y P) ∈ (Ideal.span {P} : Ideal R[X])
      rw [hEq]
      exact Ideal.subset_span (by simp)
  · intro hf
    let q := Ideal.Quotient.mkₐ R I
    have hSub : q.comp (y.comp e) = q := by
      apply MvPolynomial.algHom_ext
      intro v
      cases v
      · change q (y (e (MvPolynomial.X PlaneVar.x))) = q (MvPolynomial.X PlaneVar.x)
        rw [show e (MvPolynomial.X PlaneVar.x) = a from MvPolynomial.aeval_X ..]
        symm
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp [y]))
      · simp [q, y, e, planeVerticalPolynomial, planeHorizontalSubstitution]
    have hP : y P ∈ I := Ideal.subset_span (by simp [y])
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    have h : q (y (e f)) = q f := DFunLike.congr_fun hSub f
    rw [← h, hg, map_mul, map_mul, show q (y P) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hP,
      zero_mul]

section ActualChart

variable {S T : Type u} [CommRing S] [CommRing T] [Nontrivial T] [Algebra S T]
variable {n : ℕ} (hn : 0 < n) (a b : Fin n → T)

private abbrev ordering (_ : Type u) (n : ℕ) : ULift.{u} (Fin n) ≃ Fin n :=
  curvilinearColumnOrdering n

/-- The ideal of the actual column chart point consists of the two displayed
curvilinear equations. -/
theorem curvilinearColumnPolynomialPoint_ideal :
    (homEquivChartIdeal (curvilinearColumnPolynomialPoint hn (S := S) a b)).val =
      curvilinearPlaneIdeal (curvilinearPolynomial T a) (curvilinearMonicPolynomial T b) := by
  let D := curvilinearColumnPolynomialOperators hn a b
  change (pointOfHom (curvilinearColumnPolynomialPoint hn (S := S) a b)).toOperators.ideal = _
  rw [curvilinearColumnPolynomialPoint, pointOfHom_homOfPoint]
  change (MatrixPoint.equivOperators (MatrixPoint.equivOperators.symm D)).ideal = _
  rw [Equiv.apply_symm_apply]
  let A := curvilinearPolynomial T a
  let P := curvilinearMonicPolynomial T b
  let E := ordering T n
  let B := curvilinearBasis T E
  let Y := curvilinearCompanion T E b
  let first := B (curvilinearFirst hn)
  let e := planeHorizontalSubstitution A
  have hY : D.y = Y := rfl
  have hEval : D.evaluate = (Polynomial.aeval Y).comp e := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · rw [Operators.evaluate_x, AlgHom.comp_apply, show e (MvPolynomial.X PlaneVar.x) = A from
        MvPolynomial.aeval_X .., curvilinearPolynomial_aeval T a Y]
      rfl
    · rw [Operators.evaluate_y, AlgHom.comp_apply, show e (MvPolynomial.X PlaneVar.y) = Polynomial.X from
        MvPolynomial.aeval_X .., Polynomial.aeval_X, hY]
  have hPzero : Polynomial.aeval Y P = 0 := by
    change Polynomial.aeval Y (curvilinearMonicPolynomial T b) = 0
    rw [← curvilinearCompanion_charpoly T E hn b]
    exact LinearMap.aeval_self_charpoly Y
  have hP : P.Monic := curvilinearMonicPolynomial_monic T b
  have hdeg : P.natDegree = n := by
    unfold P curvilinearMonicPolynomial
    have hlt := curvilinearPolynomial_degree_lt T b
    rw [← Polynomial.degree_X_pow (R := T)] at hlt
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  ext f
  rw [mem_curvilinearPlaneIdeal_iff]
  change D.evaluate f = 0 ↔ P ∣ e f
  rw [hEval, AlgHom.comp_apply]
  constructor
  · intro hz
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hP]
    let r := e f %ₘ P
    have hR : Polynomial.aeval Y r = 0 := by
      have h := congrArg (Polynomial.aeval Y) (Polynomial.modByMonic_add_div (e f) P)
      simpa only [r, map_add, map_mul, hPzero, zero_mul, add_zero, hz] using h
    have hr : r.natDegree < n := by
      rw [← hdeg]
      apply Polynomial.natDegree_modByMonic_lt _ hP
      intro h
      rw [h, Polynomial.natDegree_one] at hdeg
      exact hn.ne hdeg
    let c : Fin n → T := fun i ↦ r.coeff i
    have hc : curvilinearPolynomial T c = r := by
      rw [curvilinearPolynomial, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
        Polynomial.C (r.coeff i) * Polynomial.X ^ i)]
      exact (r.as_sum_range_C_mul_X_pow' hr).symm
    have hC : B.equivFun.symm c = 0 := by
      have hv := DFunLike.congr_fun hR first
      rw [← hc, curvilinearPolynomial_aeval T c Y,
        curvilinearPolynomialOperator_on_first T E c Y first (curvilinearCompanion_pow_first T E b hn)] at hv
      exact hv
    have hCoeffs : c = 0 := B.equivFun.symm.injective (hC.trans B.equivFun.symm.map_zero.symm)
    change r = 0
    rw [← hc, hCoeffs]
    simp [curvilinearPolynomial]
  · rintro ⟨g, hg⟩
    rw [hg, map_mul, hPzero, zero_mul]

end ActualChart

end QtSelection.Geometry.Column
