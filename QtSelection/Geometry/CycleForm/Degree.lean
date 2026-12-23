module

public import QtSelection.Geometry.CycleForm
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneity of the characteristic form

The variables for the two coordinate coefficients and the characteristic
variable together have total degree equal to the matrix size.
-/

@[expose] public section

namespace QtSelection.Geometry.CycleForm

open MvPolynomial

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Viewing all three variables as multivariate, the cycle form is homogeneous. -/
theorem form_isHomogeneous (x y : Matrix ι ι R) :
    ((optionEquivLeft R Bool).symm (form x y)).IsHomogeneous (Fintype.card ι) := by
  let e := (optionEquivLeft R Bool).symm
  have hPencil (i j : ι) : (e (Polynomial.C (pencil x y i j))).IsHomogeneous 1 := by
    change (e (Polynomial.C (X false * C (x i j) + X true * C (y i j)))).IsHomogeneous 1
    simp only [e, map_add, map_mul, optionEquivLeft_symm_C_X, optionEquivLeft_symm_C_C]
    simpa only [mul_comm] using
      (isHomogeneous_C_mul_X (x i j) (some false)).add
        (isHomogeneous_C_mul_X (y i j) (some true))
  have hEntry (i j : ι) : (e ((pencil x y).charmatrix i j)).IsHomogeneous 1 := by
    by_cases h : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq, map_sub]
      simpa only [e, optionEquivLeft_symm_X] using
        (isHomogeneous_X R (none : Option Bool)).sub (hPencil i i)
    · rw [Matrix.charmatrix_apply_ne _ _ _ h, map_neg]
      exact (hPencil i j).neg
  change (e (form x y)).IsHomogeneous (Fintype.card ι)
  rw [form, Matrix.charpoly, Matrix.det_apply', map_sum]
  apply IsHomogeneous.sum
  intro σ _
  rw [map_mul, map_prod]
  have hSign : (e (↑(Equiv.Perm.sign σ : ℤ))).IsHomogeneous 0 := by
    simpa only [map_intCast] using
      (isHomogeneous_C (Option Bool) (↑(Equiv.Perm.sign σ : ℤ) : R))
  have hProduct : (∏ i : ι, e ((pencil x y).charmatrix (σ i) i)).IsHomogeneous
      (∑ _ : ι, 1) :=
    IsHomogeneous.prod _ _ _ fun i _ ↦ hEntry (σ i) i
  simpa using hSign.mul hProduct

/-- A cycle coefficient vanishes outside the total degree given by the matrix size. -/
theorem coeff_form_eq_zero_of_totalDegree_ne (x y : Matrix ι ι R) (k : ℕ) (d : Bool →₀ ℕ)
    (h : k + d false + d true ≠ Fintype.card ι) :
    ((form x y).coeff k).coeff d = 0 := by
  rw [← (optionEquivLeft R Bool).apply_symm_apply (form x y), optionEquivLeft_coeff_coeff]
  apply (form_isHomogeneous x y).coeff_eq_zero
  rw [Finsupp.degree_eq_sum, Fintype.sum_option, Fintype.sum_bool]
  simpa only [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some,
    add_assoc, add_comm (d true) (d false)] using h

/-- The coefficients in the prescribed degree determine the form for a fixed matrix size. -/
theorem form_ext {κ : Type*} [Fintype κ] [DecidableEq κ]
    {x y : Matrix ι ι R} {x' y' : Matrix κ κ R} (hCard : Fintype.card ι = Fintype.card κ)
    (h : ∀ (k : ℕ) (d : Bool →₀ ℕ), k + d false + d true = Fintype.card ι →
      ((form x y).coeff k).coeff d = ((form x' y').coeff k).coeff d) :
    form x y = form x' y' := by
  apply Polynomial.ext
  intro k
  apply MvPolynomial.ext
  intro d
  by_cases hd : k + d false + d true = Fintype.card ι
  · exact h k d hd
  · rw [coeff_form_eq_zero_of_totalDegree_ne _ _ _ _ hd,
      coeff_form_eq_zero_of_totalDegree_ne _ _ _ _ (hCard ▸ hd)]

end QtSelection.Geometry.CycleForm
