import QtSelection.Geometry.CycleForm

/-!
# Coordinate scaling of the characteristic form
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open MvPolynomial

variable {τ R : Type*} [CommSemiring R]

/-- Scale each variable by the scalar assigned to it. -/
def scaleVariables (v : τ → R) : MvPolynomial τ R →ₐ[R] MvPolynomial τ R :=
  aeval fun s ↦ v s • X s

@[simp]
theorem scaleVariables_X (v : τ → R) (s : τ) :
    scaleVariables v (X s) = v s • X s := aeval_X _ _

theorem scaleVariables_monomial (v : τ → R) (e : τ →₀ ℕ) (a : R) :
    scaleVariables v (monomial e a) = monomial e (a * e.prod fun s k ↦ v s ^ k) := by
  rw [scaleVariables, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, smul_eq_C_mul, mul_pow, algebraMap_eq, C_mul, map_prod, map_pow,
    Finset.prod_mul_distrib]
  ring

/-- Each coefficient transforms by the character of its monomial. -/
theorem coeff_scaleVariables (v : τ → R) (p : MvPolynomial τ R) (d : τ →₀ ℕ) :
    (scaleVariables v p).coeff d = p.coeff d * d.prod (fun s k ↦ v s ^ k) := by
  classical
  induction p using MvPolynomial.monomial_add_induction_on with
  | C a =>
      rw [← MvPolynomial.monomial_zero', scaleVariables_monomial]
      by_cases h : d = 0
      · subst d
        simp
      · simp [Ne.symm h]
  | monomial_add e a p _ _ ih =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, add_mul, scaleVariables_monomial]
      by_cases h : e = d
      · subst e
        simp
      · simp [coeff_monomial, h]

/-- The two scalars paired with the two pencil variables. -/
def pencilWeights {A : Type*} (u v : A) (b : Bool) : A := if b then v else u

@[simp]
theorem pencilWeights_false {A : Type*} (u v : A) : pencilWeights u v false = u := rfl

@[simp]
theorem pencilWeights_true {A : Type*} (u v : A) : pencilWeights u v true = v := rfl

variable {ι B : Type*} [CommRing B] [Fintype ι] [DecidableEq ι]

/-- Rescaling the coordinate matrices rescales the corresponding pencil variables. -/
theorem form_smul_coordinates (u v : B) (x y : Matrix ι ι B) :
    form (u • x) (v • y) = (form x y).map (scaleVariables (pencilWeights u v)).toRingHom := by
  rw [form, form, ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [pencil, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, scaleVariables_X,
    pencilWeights_false, pencilWeights_true, smul_eq_C_mul,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  ring_nf

theorem coeff_form_smul_coordinates (u v : B) (x y : Matrix ι ι B) (k : ℕ) (d : Bool →₀ ℕ) :
    ((form (u • x) (v • y)).coeff k).coeff d =
      ((form x y).coeff k).coeff d * d.prod (fun b j ↦ pencilWeights u v b ^ j) := by
  rw [form_smul_coordinates, Polynomial.coeff_map]
  exact coeff_scaleVariables _ _ _

end QtSelection.Geometry.CycleForm
