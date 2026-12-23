import QtSelection.Geometry.MonomialChart.Representable.OrbitNaturality

/-!
# Reindexing monomial-chart points

A change in the ordering of the monomial basis preserves the represented
ideal and commutes with specialization.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable.MatrixPoint

open MvPolynomial
open QuadraticChart (Plane PlaneVar)
open scoped Matrix

variable {ι κ R T : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CommRing R] [CommRing T] {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ}

omit [DecidableEq ι] [DecidableEq κ] in
private theorem submatrix_mulVec_reindex (e : ι ≃ κ) (M : Matrix ι ι R) (b : ι → R) :
    M.submatrix e.symm e.symm *ᵥ (b ∘ e.symm) = (M *ᵥ b) ∘ e.symm := by
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  have he : (b ∘ e.symm) ∘ e = b := funext fun i ↦ congrArg b (e.symm_apply_apply i)
  rw [he]

/-- Change the indexing of the chart to an equivalent list of basis words. -/
def reindex (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) :
    MatrixPoint R v where
  x := Matrix.reindexAlgEquiv R R e P.x
  y := Matrix.reindexAlgEquiv R R e P.y
  vector := P.vector ∘ e.symm
  commute := P.commute.map (Matrix.reindexAlgEquiv R R e)
  word_eq j := by
    let f := Matrix.reindexAlgEquiv R R e
    change (f P.x ^ (v j).1 * f P.y ^ (v j).2) *ᵥ (P.vector ∘ e.symm) = Pi.single j 1
    have hv : v j = w (e.symm j) := by simpa only [Equiv.apply_symm_apply] using h (e.symm j)
    rw [hv, ← map_pow f, ← map_pow f, ← map_mul f]
    change ((P.x ^ (w (e.symm j)).1 * P.y ^ (w (e.symm j)).2).submatrix e.symm e.symm) *ᵥ
      (P.vector ∘ e.symm) = Pi.single j 1
    rw [submatrix_mulVec_reindex, P.word_eq]
    funext k
    change (Pi.single (e.symm j) (1 : R) : ι → R) (e.symm k) = (Pi.single j (1 : R) : κ → R) k
    by_cases hk : k = j
    · subst k
      simp
    · rw [Pi.single_eq_of_ne (e.symm.injective.ne hk), Pi.single_eq_of_ne hk]

@[simp]
theorem reindex_x_apply (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) (i j : κ) :
    (P.reindex e h).x i j = P.x (e.symm i) (e.symm j) := rfl

@[simp]
theorem reindex_y_apply (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) (i j : κ) :
    (P.reindex e h).y i j = P.y (e.symm i) (e.symm j) := rfl

@[simp]
theorem reindex_vector_apply (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) (i : κ) :
    (P.reindex e h).vector i = P.vector (e.symm i) := rfl

theorem reindex_inverse (P : MatrixPoint R w) (e : ι ≃ κ)
    (h : ∀ i, v (e i) = w i) (h' : ∀ j, w (e.symm j) = v j) :
    (P.reindex e h).reindex e.symm h' = P := by
  apply MatrixPoint.ext_data
  · ext i j
    simp
  · ext i j
    simp
  · funext i
    simp

/-- Reindexing gives an equivalence of matrix-point descriptions. -/
def reindexEquiv (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) :
    MatrixPoint R w ≃ MatrixPoint R v := by
  have h' (j : κ) : w (e.symm j) = v j :=
    by simpa only [Equiv.apply_symm_apply] using (h (e.symm j)).symm
  exact
    { toFun := fun P ↦ P.reindex e h
      invFun := fun P ↦ P.reindex e.symm h'
      left_inv := fun P ↦ P.reindex_inverse e h h'
      right_inv := fun P ↦ P.reindex_inverse e.symm h' h }

/-- Coefficient change commutes with change of index. -/
theorem map_reindex (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) (f : R →+* T) :
    (P.reindex e h).map f = (P.map f).reindex e h := by
  apply MatrixPoint.ext_data <;> rfl

private theorem reindex_operator_apply (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i)
    (a : PlaneVar) (b : ι → R) :
    (P.reindex e h).toOperators.operator a (b ∘ e.symm) =
      (P.toOperators.operator a b) ∘ e.symm := by
  cases a
  · exact submatrix_mulVec_reindex e P.x b
  · exact submatrix_mulVec_reindex e P.y b

/-- Polynomial coordinates in the quotient undergo the same reindexing. -/
theorem reindex_orbit (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i)
    (p : Plane (R := R)) :
    (P.reindex e h).toOperators.orbit p = (P.toOperators.orbit p) ∘ e.symm := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [C_eq_smul_one, map_smul, Operators.orbit_one]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    rfl
  | mul_X p a hp =>
    rw [mul_comm p (X a), Operators.orbit_X_mul, Operators.orbit_X_mul, hp, reindex_operator_apply]

/-- Reordering the basis preserves the embedded plane ideal. -/
@[simp]
theorem reindex_ideal (P : MatrixPoint R w) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) :
    (P.reindex e h).toOperators.ideal = P.toOperators.ideal := by
  ext p
  rw [(P.reindex e h).toOperators.mem_ideal_iff_orbit_eq_zero, P.toOperators.mem_ideal_iff_orbit_eq_zero,
    reindex_orbit]
  constructor
  · intro hp
    funext i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hp (e i)
  · intro hp
    rw [hp]
    rfl

end QtSelection.Geometry.MonomialChart.Representable.MatrixPoint
