import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Jacobian determinant of projective chart change

An affine projective chart change inverts its pivot coordinate and
divides every other coordinate by it. With the pivot replaced in the
same position, the determinant of the cotangent change is the negative
inverse pivot raised to the number of homogeneous coordinates.
-/

noncomputable section

open Module

namespace QtSelection.Geometry.Canonical.ProjectiveCech

private theorem det_eq_diag_of_offDiagonalOnlyInRow {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (p : ι)
    (h : ∀ i j, i ≠ p → i ≠ j → A i j = 0) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    have hm : ∃ j, σ j ≠ j := by
      by_contra! hh
      exact hσ (Equiv.ext hh)
    obtain ⟨j, hj⟩ := hm
    have hq : ∃ k, σ k ≠ p ∧ σ k ≠ k := by
      by_cases he : σ j = p
      · have hjp : j ≠ p := fun h ↦ hj (he.trans h.symm)
        have hpp : σ p ≠ p := fun hp ↦ hjp (σ.injective (he.trans hp.symm))
        exact ⟨p, hpp, hpp⟩
      · exact ⟨j, he, hj⟩
    obtain ⟨k, hkp, hk⟩ := hq
    have hz : (∏ i, A (σ i) i) = 0 :=
      Finset.prod_eq_zero (f := fun i ↦ A (σ i) i) (Finset.mem_univ k) (h (σ k) k hkp hk)
    rw [hz, smul_zero]
  · simp

variable {R C M : Type*} [CommRing R] [CommRing C] [Algebra R C]
  [AddCommGroup M] [Module C M] [Module R M]
variable {n : ℕ}

/-- The coordinates of a projective chart after swapping its homogeneous
denominator with the pivot. -/
def projectiveChartCoordinates (z : Fin (n + 1) → C) (p : Fin (n + 1)) (u : Cˣ)
    (i : Fin (n + 1)) : C :=
  if i = p then (↑u⁻¹ : C) else z i * (↑u⁻¹ : C)

/-- The coefficients of the differentials after the pivot coordinate change. -/
def projectiveCotangentColumns (v : Fin (n + 1) → M) (z : Fin (n + 1) → C)
    (p : Fin (n + 1)) (t : C) (i : Fin (n + 1)) : M :=
  if i = p then -(t ^ 2) • v p else -(z i * t ^ 2) • v p + t • v i

theorem projectiveChartCoordinates_deriv (D : Derivation R C M)
    (z : Fin (n + 1) → C) (p : Fin (n + 1)) (u : Cˣ) (hu : (u : C) = z p) :
    (fun i ↦ D (projectiveChartCoordinates z p u i)) =
      projectiveCotangentColumns (D ∘ z) z p (↑u⁻¹ : C) := by
  let t : C := ↑u⁻¹
  have ht : D t = (-(t ^ 2)) • D (z p) := by
    have h := D.leibniz_of_mul_eq_one (Units.inv_mul u)
    change D t = (-(t ^ 2)) • D (u : C) at h
    rwa [hu] at h
  funext i
  by_cases hi : i = p
  · subst i
    simpa [projectiveChartCoordinates, projectiveCotangentColumns] using ht
  · simp only [projectiveChartCoordinates, projectiveCotangentColumns, ite_eq_right hi,
      Function.comp_apply]
    rw [D.leibniz, ht, smul_smul, mul_neg]

/-- The projective cotangent change has determinant `-t^(n+2)` in dimension `n+1`. -/
theorem projectiveCotangentColumns_det (b : Basis (Fin (n + 1)) C M)
    (z : Fin (n + 1) → C) (p : Fin (n + 1)) (t : C) :
    b.det (projectiveCotangentColumns b z p t) = -(t ^ (n + 2)) := by
  classical
  let w := projectiveCotangentColumns b z p t
  have hwp : w p = (-(t ^ 2)) • b p := by simp [w, projectiveCotangentColumns]
  have hw (i : Fin (n + 1)) (hi : i ≠ p) : w i =
      (- (z i * t ^ 2)) • b p + t • b i := by
    simp [w, projectiveCotangentColumns, hi]
  let A := b.toMatrix (w)
  have hA (i j : Fin (n + 1)) : A i j = b.repr (w j) i :=
    b.toMatrix_apply _ i j
  have hz (i j : Fin (n + 1)) (hi : i ≠ p) (hij : i ≠ j) : A i j = 0 := by
    rw [hA]
    by_cases hj : j = p
    · subst j
      simp [hwp, hi.symm]
    · simp [hw j hj, hi.symm, hij.symm]
  have hdiag (i : Fin (n + 1)) (hi : i ≠ p) : A i i = t := by
    rw [hA]
    simp [hw i hi, hi.symm]
  have hdp : A p p = -(t ^ 2) := by simp [hA, hwp]
  change b.det (w) = -(t ^ (n + 2))
  rw [b.det_apply, show b.toMatrix (w) = A from rfl,
    det_eq_diag_of_offDiagonalOnlyInRow A p hz, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p),
    hdp]
  have hprod : (∏ i ∈ Finset.univ.erase p, A i i) = t ^ n := by
    rw [Finset.prod_congr rfl (fun i hi ↦ hdiag i (Finset.ne_of_mem_erase hi)), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp
  rw [hprod, mul_neg, ← pow_add]

end QtSelection.Geometry.Canonical.ProjectiveCech
