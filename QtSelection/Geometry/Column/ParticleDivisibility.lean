module

public import QtSelection.Geometry.Column.SchurSupport
public import PartitionDivision.TauCeti.Combinatorics.Young.BetaNumbers
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# A single-column factor in the particle numerator

Either the Schur factor vanishes at a given marked column, or the row factors
selected by the beta-numbers supply the full required power of its linear factor.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace QtSelection.Geometry.Column

open Polynomial TauCeti

/-- When all of the first `h` row polynomials are divisible by `X - C z`, a
marked column of height `h` supplies one factor of `X - C z` per marked
coordinate in the particle numerator. The other coordinates are arbitrary
elements of the common coefficient algebra. -/
theorem pow_X_sub_C_dvd_particleNumerator_at_column {K A : Type*} [CommRing K]
    [CommRing A] [Algebra K A] (h : ℕ) (f : Coinvariant K h →ₐ[K] A)
    (s : Finset (Fin h)) (r : ℕ) (e : Fin s.card ≃ ↥s)
    (y : Fin (s.card + r) → A)
    (hy : ∀ i : Fin s.card, y (i.castAdd r) = f (coordinate K h (e i).val))
    (μ : YoungDiagram) (F : ℕ → Polynomial A) (z : A)
    (hroot : ∀ i, 0 < i → i ≤ h → X - C z ∣ F i) :
    (X - C z) ^ s.card ∣
      C (MvPolynomial.aeval y (diagramSchurPoly (s.card + r) K μ)) *
        ∏ i : Fin (s.card + r), F (μ.betaNumber (s.card + r) i.val + 1) := by
  have hmarks : s.card ≤ h := by
    simpa only [Fintype.card_fin] using s.card_le_univ
  by_cases hbound : s.card + μ.rowLen r ≤ h
  · let G (i : Fin (s.card + r)) := F (μ.betaNumber (s.card + r) i.val + 1)
    change _ ∣ _ * ∏ i : Fin (s.card + r), G i
    apply dvd_mul_of_dvd_right
    rw [← Fin.prod_congr' G (Nat.add_comm r s.card), Fin.prod_univ_add]
    apply dvd_mul_of_dvd_right
    rw [← Fin.prod_const s.card (X - C z)]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hroot _ (Nat.succ_pos _) ?_
    simp only [Fin.val_cast, Fin.val_natAdd, YoungDiagram.betaNumber_def]
    have hrow := μ.rowLen_anti r (r + i.val) (Nat.le_add_right _ _)
    omega
  · rw [aeval_diagramSchurPoly_selected_additional_eq_zero h f s r e y hy μ (by omega),
      map_zero, zero_mul]
    exact dvd_zero _

/-- On an algebra recording distinct columns, the product of their marked
linear factors divides the particle numerator. Each column may reorder the
marked alphabet to put its own coordinates first. -/
theorem prod_pow_X_sub_C_dvd_particleNumerator {K A ι : Type*} [CommRing K]
    [CommRing A] [Algebra K A] [Fintype ι] {m : ℕ}
    (h : ι → ℕ) (f : ∀ j, Coinvariant K (h j) →ₐ[K] A)
    (s : ∀ j, Finset (Fin (h j))) (r : ι → ℕ)
    (e : ∀ j, Fin (s j).card ≃ ↥(s j))
    (order : ∀ j, Fin ((s j).card + r j) ≃ Fin m)
    (y : Fin m → A)
    (hy : ∀ j (i : Fin (s j).card),
      y (order j (i.castAdd (r j))) = f j (coordinate K (h j) (e j i).val))
    (μ : YoungDiagram) (F : ℕ → Polynomial A) (z : ι → A)
    (hroot : ∀ j i, 0 < i → i ≤ h j → X - C (z j) ∣ F i)
    (hdistinct : Pairwise fun j k ↦ IsUnit (z j - z k)) :
    (∏ j, (X - C (z j)) ^ (s j).card) ∣
      C (MvPolynomial.aeval y (diagramSchurPoly m K μ)) *
        ∏ i : Fin m, F (μ.betaNumber m i.val + 1) := by
  apply Fintype.prod_dvd_of_coprime
  · intro j k hjk
    exact (isCoprime_X_sub_C_of_isUnit_sub (hdistinct hjk)).pow
  · intro j
    have hm : (s j).card + r j = m := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (order j)
    have hrowProduct :
        (∏ i : Fin ((s j).card + r j), F (μ.betaNumber ((s j).card + r j) i.val + 1)) =
          ∏ i : Fin m, F (μ.betaNumber m i.val + 1) :=
      congrArg (fun n ↦ ∏ i : Fin n, F (μ.betaNumber n i.val + 1)) hm
    have heval := MvPolynomial.aeval_rename (order j) y
      (diagramSchurPoly ((s j).card + r j) K μ)
    rw [rename_diagramSchurPoly] at heval
    rw [heval, ← hrowProduct]
    exact pow_X_sub_C_dvd_particleNumerator_at_column (h j) (f j) (s j) (r j)
      (e j) (y ∘ order j) (hy j) μ F (z j) (hroot j)

end QtSelection.Geometry.Column
