import QtSelection.Geometry.MonomialChart.Representable.CycleForm

/-!
# Rescaling monomial chart coordinates

Rescaling the plane changes the chosen word basis by the diagonal matrix of
its monomial characters. Conjugating by this change of basis yields the
rescaled chart operators and cyclic vector.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open MvPolynomial
open QuadraticChart (PlaneVar Plane)

universe u v

variable {ι : Type u} {R : Type v} [CommRing R]
variable {w : ι → ℕ × ℕ}

/-- The character of a word in the two rescaling parameters. -/
def wordScale (u v : Rˣ) (e : ℕ × ℕ) : Rˣ := u ^ e.1 * v ^ e.2

private def scaleWordBasis (u v : Rˣ) (w : ι → ℕ × ℕ) : (ι → R) ≃ₗ[R] (ι → R) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (wordScale u v (w i))

private theorem scaleWordBasis_apply (u v : Rˣ) (f : ι → R) (i : ι) :
    scaleWordBasis u v w f i = (wordScale u v (w i) : R) * f i := rfl

private theorem scaleWordBasis_symm_apply (u v : Rˣ) (f : ι → R) (i : ι) :
    (scaleWordBasis u v w).symm f i = (↑((wordScale u v (w i))⁻¹) : R) * f i := rfl

variable [Fintype ι] [DecidableEq ι]

private theorem scaleWordBasis_basis (u v : Rˣ) (i : ι) :
    scaleWordBasis u v w (Pi.basisFun R ι i) = (wordScale u v (w i) : R) • Pi.basisFun R ι i := by
  funext j
  by_cases h : j = i
  · subst j; rfl
  · simp [scaleWordBasis_apply, Pi.basisFun_apply, h]

local notation "B" => Pi.basisFun R ι

/-- Rescale the coordinates of a chart point in its rescaled word basis. -/
def rescaleChartOperators (P : Operators B w) (u v : Rˣ) : Operators B w where
  x := (u : R) • (scaleWordBasis u v w).symm.conjAlgEquiv R P.x
  y := (v : R) • (scaleWordBasis u v w).symm.conjAlgEquiv R P.y
  vector := (scaleWordBasis u v w).symm P.vector
  commute := by
    unfold Commute SemiconjBy
    rw [smul_mul_smul, smul_mul_smul, mul_comm (u : R) (v : R), ← map_mul, ← map_mul, P.commute.eq]
  word_eq i := by
    have h := P.word_eq i
    rw [smul_pow, smul_pow, smul_mul_smul, ← map_pow, ← map_pow, ← map_mul,
      LinearMap.smul_apply]
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    change (wordScale u v (w i) : R) • (scaleWordBasis u v w).symm
      ((P.x ^ (w i).1 * P.y ^ (w i).2) P.vector) = B i
    rw [h]
    apply (scaleWordBasis u v w).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, scaleWordBasis_basis]

/-- Rescale plane variables in the coordinates used by the monomial charts. -/
def namedChartPlaneScale (u v : Rˣ) : Plane (R := R) →ₐ[R] Plane (R := R) :=
  aeval (fun | PlaneVar.x => C (u : R) * X .x | PlaneVar.y => C (v : R) * X .y)

theorem rescaleChartOperators_evaluate (P : Operators B w) (u v : Rˣ) :
    (rescaleChartOperators P u v).evaluate =
      ((scaleWordBasis u v w).symm.conjAlgEquiv R).toAlgHom.comp
        (P.evaluate.comp (namedChartPlaneScale u v)) := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> simp only [Operators.evaluate_x, Operators.evaluate_y, rescaleChartOperators,
    AlgHom.comp_apply, namedChartPlaneScale, aeval_X, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def] <;> rfl

/-- The plane ideal of the rescaled chart point is the inverse image under
rescaling of its original plane ideal. -/
theorem rescaleChartOperators_ideal (P : Operators B w) (u v : Rˣ) :
    (rescaleChartOperators P u v).ideal = Ideal.comap (namedChartPlaneScale u v).toRingHom P.ideal := by
  ext f
  change (rescaleChartOperators P u v).evaluate f = 0 ↔ P.evaluate (namedChartPlaneScale u v f) = 0
  rw [rescaleChartOperators_evaluate, AlgHom.comp_apply, AlgHom.comp_apply]
  exact map_eq_zero_iff _ ((scaleWordBasis u v w).symm.conjAlgEquiv R).injective

/-- Rescale the matrices and cyclic vector of the chart point. -/
def MatrixPoint.rescaleChart (P : MatrixPoint R w) (u v : Rˣ) : MatrixPoint R w :=
  MatrixPoint.ofOperators (rescaleChartOperators P.toOperators u v)

theorem MatrixPoint.rescaleChart_x (P : MatrixPoint R w) (u v : Rˣ) (i j : ι) :
    (P.rescaleChart u v).x i j =
      (u : R) * (↑((wordScale u v (w i))⁻¹) : R) * (wordScale u v (w j) : R) * P.x i j := by
  unfold MatrixPoint.rescaleChart MatrixPoint.ofOperators rescaleChartOperators
  simp only [LinearMap.toMatrixAlgEquiv'_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, scaleWordBasis_symm_apply]
  have h := scaleWordBasis_basis (w := w) u v j
  rw [Pi.basisFun_apply] at h
  rw [h, map_smul]
  simp only [MatrixPoint.toOperators, Matrix.toLinAlgEquiv'_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col_apply]
  ring

theorem MatrixPoint.rescaleChart_y (P : MatrixPoint R w) (u v : Rˣ) (i j : ι) :
    (P.rescaleChart u v).y i j =
      (v : R) * (↑((wordScale u v (w i))⁻¹) : R) * (wordScale u v (w j) : R) * P.y i j := by
  unfold MatrixPoint.rescaleChart MatrixPoint.ofOperators rescaleChartOperators
  simp only [LinearMap.toMatrixAlgEquiv'_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, scaleWordBasis_symm_apply]
  have h := scaleWordBasis_basis (w := w) u v j
  rw [Pi.basisFun_apply] at h
  rw [h, map_smul]
  simp only [MatrixPoint.toOperators, Matrix.toLinAlgEquiv'_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col_apply]
  ring

theorem MatrixPoint.rescaleChart_vector (P : MatrixPoint R w) (u v : Rˣ) (i : ι) :
    (P.rescaleChart u v).vector i = (↑((wordScale u v (w i))⁻¹) : R) * P.vector i := rfl

theorem MatrixPoint.rescaleChart_map {T : Type*} [CommRing T] (f : R →+* T) (P : MatrixPoint R w)
    (u v : Rˣ) : (P.rescaleChart u v).map f = (P.map f).rescaleChart (Units.map f u) (Units.map f v) := by
  apply MatrixPoint.ext_data
  · ext i j
    simp [MatrixPoint.map, MatrixPoint.rescaleChart_x, wordScale]
  · ext i j
    simp [MatrixPoint.map, MatrixPoint.rescaleChart_y, wordScale]
  · funext i
    simp [MatrixPoint.map, MatrixPoint.rescaleChart_vector, wordScale]

/-- The form of a rescaled point is obtained by rescaling the two matrices
in the original basis. -/
theorem MatrixPoint.rescaleChart_cycleForm (P : MatrixPoint R w) (u v : Rˣ) :
    (P.rescaleChart u v).cycleForm = CycleForm.form ((u : R) • P.x) ((v : R) • P.y) := by
  let D := Matrix.diagonal (fun i ↦ (wordScale u v (w i) : R))
  let E := Matrix.diagonal (fun i ↦ (↑((wordScale u v (w i))⁻¹) : R))
  have hInv : D * E = 1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Units.mul_inv, Matrix.diagonal_one]
  have hX : (P.rescaleChart u v).x = E * ((u : R) • P.x) * D := by
    apply Matrix.ext
    intro i j
    unfold D E
    rw [MatrixPoint.rescaleChart_x, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hY : (P.rescaleChart u v).y = E * ((v : R) • P.y) * D := by
    apply Matrix.ext
    intro i j
    unfold D E
    rw [MatrixPoint.rescaleChart_y, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [MatrixPoint.cycleForm, hX, hY, CycleForm.form_conjugate _ _ _ _ hInv]

section ChartRing

variable (S : Type*) [CommRing S] (w : ι → ℕ × ℕ)

/-- The endomorphism of the universal monomial chart induced by scaling the plane. -/
def chartScale (u v : Sˣ) : CoordinateRing S w →ₐ[S] CoordinateRing S w :=
  homOfPoint ((pointOfHom (AlgHom.id S (CoordinateRing S w))).rescaleChart
    (Units.map (algebraMap S (CoordinateRing S w)) u) (Units.map (algebraMap S (CoordinateRing S w)) v))

theorem pointOfHom_comp_chartScale [Algebra S R] (f : CoordinateRing S w →ₐ[S] R) (u v : Sˣ) :
    pointOfHom (f.comp (chartScale S w u v)) =
      (pointOfHom f).rescaleChart (Units.map (algebraMap S R) u) (Units.map (algebraMap S R) v) := by
  rw [pointOfHom_comp, chartScale, pointOfHom_homOfPoint, MatrixPoint.rescaleChart_map]
  have h (a : Sˣ) : Units.map f.toRingHom.toMonoidHom
      (Units.map (algebraMap S (CoordinateRing S w)).toMonoidHom a) =
      Units.map (algebraMap S R).toMonoidHom a := by
    apply Units.ext
    exact f.commutes (a : S)
  have hP := pointOfHom_comp f (AlgHom.id S (CoordinateRing S w))
  rw [AlgHom.comp_id] at hP
  calc
    _ = (pointOfHom f).rescaleChart
        (Units.map f.toRingHom.toMonoidHom (Units.map (algebraMap S (CoordinateRing S w)).toMonoidHom u))
        (Units.map f.toRingHom.toMonoidHom (Units.map (algebraMap S (CoordinateRing S w)).toMonoidHom v)) :=
      congrArg (fun (P : MatrixPoint R w) ↦ P.rescaleChart
        (Units.map f.toRingHom.toMonoidHom (Units.map (algebraMap S (CoordinateRing S w)).toMonoidHom u))
        (Units.map f.toRingHom.toMonoidHom (Units.map (algebraMap S (CoordinateRing S w)).toMonoidHom v))) hP.symm
    _ = _ := congrArg₂ (pointOfHom f).rescaleChart (h u) (h v)

end ChartRing

end QtSelection.Geometry.MonomialChart.Representable
