import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicMatrices
import QtSelection.Geometry.MonomialChart.Representable.OrbitNaturality

/-!
# Intertwining the multiplication matrices of nested chart points
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MvPolynomial MonomialChart MonomialChart.Representable
open QuadraticChart (Plane PlaneVar)

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "Par" => linePreserving (R := R) (ι := ι)

/-- Passing to the quotient by the distinguished coordinate gives the
ordinary multiplication matrix on the other coordinates. -/
def quotientMatrix : Par →ₐ[R] Matrix ι ι R where
  toFun M := M.val.submatrix some some
  map_one' := by ext i j; simp [Matrix.one_apply, Matrix.submatrix_apply]
  map_mul' M N := by
    ext i j
    change (M.val * N.val) (some i) (some j) =
      (M.val.submatrix some some * N.val.submatrix some some) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option]
    simp only [(mem_linePreserving_iff _).mp M.prop i, zero_mul, zero_add,
      Matrix.submatrix_apply]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext i j
    change (algebraMap R (Matrix (Option ι) (Option ι) R) r) (some i) (some j) =
      (algebraMap R (Matrix ι ι R) r) i j
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
      Option.some.injEq]

/-- Forget the coordinate in the distinguished line. -/
def quotientVector : (Option ι → R) →ₗ[R] (ι → R) :=
  LinearMap.funLeft R R some

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem quotientVector_apply (w : Option ι → R) (i : ι) :
    quotientVector w i = w (some i) := rfl

theorem quotientMatrix_mulVec (M : Par) (w : Option ι → R) :
    quotientMatrix M *ᵥ quotientVector w = quotientVector (M.val *ᵥ w) := by
  funext i
  change ∑ j : ι, M.val (some i) (some j) * w (some j) =
    ∑ j : Option ι, M.val (some i) j * w j
  rw [Fintype.sum_option, (mem_linePreserving_iff _).mp M.prop i, zero_mul, zero_add]

variable {e : ι → ℕ × ℕ} {d : κ → ℕ × ℕ}
  (P : MatrixPoint R e) (Q : MatrixPoint R d)

/-- Quotienting the larger family gives an intertwiner of their cyclic modules. -/
def coordinateProjection (h : P.toOperators.ideal ≤ Q.toOperators.ideal) :
    (ι → R) →ₗ[R] (κ → R) :=
  Q.toOperators.quotientEquiv.toLinearMap.comp ((Ideal.Quotient.factorₐ R h).toLinearMap.comp
    P.toOperators.quotientEquiv.symm.toLinearMap)

@[simp] theorem coordinateProjection_orbit (h : P.toOperators.ideal ≤ Q.toOperators.ideal)
    (p : Plane (R := R)) :
    coordinateProjection P Q h (P.toOperators.orbit p) = Q.toOperators.orbit p := by
  rw [← Operators.quotientEquiv_mk, ← Operators.quotientEquiv_mk]
  change Q.toOperators.quotientEquiv (Ideal.Quotient.factorₐ R h
    (P.toOperators.quotientEquiv.symm (P.toOperators.quotientEquiv _))) = _
  rw [LinearEquiv.symm_apply_apply, Ideal.Quotient.factorₐ_apply_mk]

theorem coordinateProjection_vector (h : P.toOperators.ideal ≤ Q.toOperators.ideal) :
    coordinateProjection P Q h P.vector = Q.vector := by
  change coordinateProjection P Q h P.toOperators.vector = Q.toOperators.vector
  simpa only [Operators.orbit_one] using coordinateProjection_orbit P Q h (1 : Plane (R := R))

theorem coordinateProjection_operator (h : P.toOperators.ideal ≤ Q.toOperators.ideal)
    (u : PlaneVar) (v : ι → R) :
    coordinateProjection P Q h (P.toOperators.operator u v) =
      Q.toOperators.operator u (coordinateProjection P Q h v) := by
  obtain ⟨p, rfl⟩ := P.toOperators.orbit_surjective v
  rw [← Operators.orbit_X_mul, coordinateProjection_orbit, coordinateProjection_orbit,
    Operators.orbit_X_mul]

/-- An intertwiner taking the cyclic vector to the cyclic vector transports
the evaluations of all plane polynomials. -/
theorem orbit_eq_of_intertwining (π : (ι → R) →ₗ[R] (κ → R))
    (hv : π P.vector = Q.vector)
    (hOp : ∀ u : PlaneVar, ∀ v, π (P.toOperators.operator u v) =
      Q.toOperators.operator u (π v)) (p : Plane (R := R)) :
    π (P.toOperators.orbit p) = Q.toOperators.orbit p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [C_eq_smul_one, map_smul, map_smul, map_smul, Operators.orbit_one, Operators.orbit_one]
    change r • π P.vector = r • Q.vector
    rw [hv]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u hp =>
    rw [mul_comm p (X u), Operators.orbit_X_mul, Operators.orbit_X_mul, hOp, hp]

/-- The source ideal is contained in the target ideal of such an intertwiner. -/
theorem ideal_le_of_intertwining (π : (ι → R) →ₗ[R] (κ → R))
    (hv : π P.vector = Q.vector)
    (hOp : ∀ u : PlaneVar, ∀ v, π (P.toOperators.operator u v) =
      Q.toOperators.operator u (π v)) :
    P.toOperators.ideal ≤ Q.toOperators.ideal := by
  intro p hp
  rw [P.toOperators.mem_ideal_iff_orbit_eq_zero] at hp
  apply (Q.toOperators.mem_ideal_iff_orbit_eq_zero p).mpr
  rw [← orbit_eq_of_intertwining P Q π hv hOp p, hp, map_zero]

/-- An intertwiner taking cyclic vectors to cyclic vectors is the
canonical surjection of quotient coordinate modules. -/
theorem coordinateProjection_eq_of_intertwining (π : (ι → R) →ₗ[R] (κ → R))
    (hv : π P.vector = Q.vector)
    (hOp : ∀ u : PlaneVar, ∀ v, π (P.toOperators.operator u v) =
      Q.toOperators.operator u (π v)) (h : P.toOperators.ideal ≤ Q.toOperators.ideal) :
    coordinateProjection P Q h = π := by
  apply LinearMap.ext
  intro v
  obtain ⟨p, rfl⟩ := P.toOperators.orbit_surjective v
  rw [coordinateProjection_orbit, orbit_eq_of_intertwining P Q π hv hOp]


end QtSelection.Geometry.NestedCommutator
