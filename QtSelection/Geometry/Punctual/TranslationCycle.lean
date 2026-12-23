import QtSelection.Geometry.AffineFamily.CoordinateChange
import QtSelection.Geometry.CycleForm.DisjointUnion
import QtSelection.Geometry.QuadraticChart

/-!
# Translation of plane families and their characteristic forms
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open MvPolynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Translating both coordinates shifts the characteristic variable by the
linear form of the translation. -/
theorem form_add_scalar (x y : Matrix ι ι R) (c : R × R) :
    form (x + Matrix.scalar ι c.1) (y + Matrix.scalar ι c.2) =
      (form x y).comp (Polynomial.X - Polynomial.C (linearForm c)) := by
  have hPencil : pencil (x + Matrix.scalar ι c.1) (y + Matrix.scalar ι c.2) =
      pencil x y - Matrix.scalar ι (-linearForm c) := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [pencil, linearForm, Matrix.scalar, mul_add]
      ring
    · simp [pencil, Matrix.scalar, Matrix.diagonal_apply_ne _ h]
  rw [form, form, hPencil, Matrix.charpoly_sub_scalar, map_neg, sub_eq_add_neg]

/-- The corresponding translation formula for a finite free algebra. -/
theorem formOfAlgebra_add_algebraMap {A : Type*} [CommRing A] [Algebra R A]
    (B : Module.Basis ι R A) (x y : A) (c : R × R) :
    formOfAlgebra B (x + algebraMap R A c.1) (y + algebraMap R A c.2) =
      (formOfAlgebra B x y).comp (Polynomial.X - Polynomial.C (linearForm c)) := by
  simp only [formOfAlgebra, map_add, AlgHom.commutes]
  exact form_add_scalar _ _ c

end QtSelection.Geometry.CycleForm

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial QuadraticChart

variable {S R : Type*} [CommRing S] [CommRing R]

/-- Read a coordinate of the translation vector. -/
def planeTranslationValue (c : R × R) : PlaneVar → R
  | .x => c.1
  | .y => c.2

/-- A coordinate translation, written with the inverse substitution so that
it adds `c` to the coordinates of the embedded family. -/
def planeTranslation (c : R × R) : Plane (R := R) ≃ₐ[R] Plane (R := R) :=
  AlgEquiv.ofAlgHom
    (bind₁ fun i : PlaneVar ↦ X i - C (planeTranslationValue c i))
    (bind₁ fun i : PlaneVar ↦ X i + C (planeTranslationValue c i))
    (by apply MvPolynomial.algHom_ext; intro i; simp [bind₁_X_right])
    (by apply MvPolynomial.algHom_ext; intro i; simp [bind₁_X_right])

@[simp] theorem planeTranslation_X (c : R × R) (i : PlaneVar) :
    planeTranslation c (X i) = X i - C (planeTranslationValue c i) := by
  change bind₁ _ (X i) = _
  rw [bind₁_X_right]

@[simp] theorem planeTranslation_symm (c : R × R) :
    (planeTranslation c).symm = planeTranslation (-c.1, -c.2) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  have h : (planeTranslation c).symm (X i) = X i + C (planeTranslationValue c i) := by
    change bind₁ _ (X i) = _
    rw [bind₁_X_right]
  change (planeTranslation c).symm (X i) = planeTranslation _ (X i)
  rw [h, planeTranslation_X]
  cases i <;> simp [planeTranslationValue]

theorem extend_planeTranslation (f : S →+* R) (c : S × S) :
    PolynomialCoordinateChange.extend f (planeTranslation c) = planeTranslation (f c.1, f c.2) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  change PolynomialCoordinateChange.extend f (planeTranslation c) (X i) = planeTranslation _ (X i)
  rw [PolynomialCoordinateChange.extend_X, planeTranslation_X, planeTranslation_X, map_sub]
  cases i <;> simp [planeTranslationValue]

section Family

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "q[" F "]" => Ideal.Quotient.mk (AffineFamily.ideal F)

/-- Transporting the finite quotient basis along a coordinate translation
gives the translated characteristic form over any coefficient ring. -/
theorem translatedFamily_formOfAlgebra (F : AffineFamily PlaneVar R n)
    (B : Module.Basis ι R (Plane (R := R) ⧸ F.ideal)) (c : R × R) :
    let G := F.coordinateChange (planeTranslation c)
    let e := F.coordinateChangeQuotientEquiv (planeTranslation c)
    CycleForm.formOfAlgebra (B.map e.toLinearEquiv) (q[G] (X .x)) (q[G] (X .y)) =
      (CycleForm.formOfAlgebra B (q[F] (X .x)) (q[F] (X .y))).comp
        (Polynomial.X - Polynomial.C (CycleForm.linearForm c)) := by
  let G := F.coordinateChange (planeTranslation c)
  let e := F.coordinateChangeQuotientEquiv (planeTranslation c)
  change CycleForm.formOfAlgebra (B.map e.toLinearEquiv) (q[G] (X .x)) (q[G] (X .y)) = _
  have h (i : PlaneVar) :
      e (q[F] (X i + C (planeTranslationValue c i))) = q[G] (X i) := by
    rw [AffineFamily.coordinateChangeQuotientEquiv_mk]
    congr 1
    rw [map_add, planeTranslation_X, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq]
    exact sub_add_cancel _ _
  have hConst (r : R) : q[F] (C r) = algebraMap R (Plane (R := R) ⧸ F.ideal) r := by
    rw [← MvPolynomial.algebraMap_eq]
    exact (Ideal.Quotient.mkₐ R F.ideal).commutes r
  have hx : e (q[F] (X .x) + algebraMap R _ c.1) = q[G] (X .x) := by
    simpa only [planeTranslationValue, map_add, hConst] using h .x
  have hy : e (q[F] (X .y) + algebraMap R _ c.2) = q[G] (X .y) := by
    simpa only [planeTranslationValue, map_add, hConst] using h .y
  rw [← hx, ← hy, CycleForm.formOfAlgebra_mapEquiv, CycleForm.formOfAlgebra_add_algebraMap]

end Family

end QtSelection.Geometry.MonomialChart.Atlas
