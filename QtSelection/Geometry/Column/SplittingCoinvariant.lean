import QtSelection.Geometry.Column.Coinvariant
import QtSelection.Geometry.Column.SplittingTower

/-!
# The rank of the ordinary coinvariant algebra
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}

/-- The coefficients of the ordered linear factors are signed elementary symmetric functions. -/
theorem splittingProduct_coeff (x : Fin n → A) {k : ℕ} (hk : k ≤ n) :
    (splittingProduct x).coeff k =
      (-1) ^ (n - k) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) R (n - k)) := by
  let s := (Finset.univ : Finset (Fin n)).val.map x
  have hs : s.card = n := by simp [s]
  have hprod : splittingProduct x = (s.map fun a ↦ X - C a).prod := by
    rw [splittingProduct, Finset.prod_eq_multiset_prod]
    dsimp only [s]
    rw [Multiset.map_map]
    rfl
  rw [hprod, Multiset.prod_X_sub_C_coeff s (hs.symm ▸ hk), hs,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]

variable (K : Type*) [CommRing K] (n : ℕ)

end QtSelection.Geometry.Column
