import QtSelection.Geometry.Polygraph.PartialElimination

/-!
# Reflecting equality of polynomial ideals through their degree filtration
-/

namespace QtSelection.Geometry.Polygraph

open Polynomial

variable {A : Type*} [CommRing A]

/-- If a polynomial ideal lies in another and all their partial elimination
ideals agree, successive leading-term cancellation gives equality. -/
theorem polynomialIdeal_eq_of_partialEliminationIdeal_le {J L : Ideal (Polynomial A)}
    (hJL : J ≤ L) (hElim : ∀ m, partialEliminationIdeal L m ≤ partialEliminationIdeal J m) : J = L := by
  apply le_antisymm hJL
  have aux (n : ℕ) : ∀ p : Polynomial A, p.natDegree = n → p ∈ L → p ∈ J := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp hpL
      by_cases hp₀ : p = 0
      · simp [hp₀]
      have hpC : p.coeff n ≠ 0 := by
        rw [← hp]
        exact leadingCoeff_ne_zero.mpr hp₀
      have hpE : p.coeff n ∈ partialEliminationIdeal L (n + 1) :=
        mem_partialEliminationIdeal_succ.mpr ⟨p, hpL, hp.le, rfl⟩
      obtain ⟨q, hqJ, hqLe, hCoeff⟩ := mem_partialEliminationIdeal_succ.mp (hElim (n + 1) hpE)
      have hqC : q.coeff n ≠ 0 := hCoeff ▸ hpC
      have hq₀ : q ≠ 0 := by
        intro h
        exact hqC (h ▸ Polynomial.coeff_zero n)
      have hq : q.natDegree = n := le_antisymm hqLe (le_natDegree_of_ne_zero hqC)
      have hlead : p.leadingCoeff = q.leadingCoeff := by
        rw [leadingCoeff, leadingCoeff, hp, hq]
        exact hCoeff.symm
      have hDiff : (p - q).degree < p.degree :=
        degree_sub_lt_left (by rw [degree_eq_natDegree hp₀, degree_eq_natDegree hq₀, hp, hq]) hp₀ hlead
      have hDiffJ : p - q ∈ J := by
        by_cases hz : p - q = 0
        · simp [hz]
        · rw [degree_eq_natDegree hz, degree_eq_natDegree hp₀, hp] at hDiff
          exact ih _ (WithBot.coe_lt_coe.mp hDiff) _ rfl (L.sub_mem hpL (hJL hqJ))
      rw [← sub_add_cancel p q]
      exact J.add_mem hDiffJ hqJ
  exact fun p hp ↦ aux p.natDegree p rfl hp

end QtSelection.Geometry.Polygraph
