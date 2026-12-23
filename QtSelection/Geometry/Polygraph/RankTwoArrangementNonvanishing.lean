import QtSelection.Geometry.Polygraph.RankTwoArrangementComponents
import QtSelection.Geometry.Polygraph.RankTwoEvaluation

/-!
# A component witness for the rank-two basis indices
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

/-- The two entries of Haiman's exponent pair. -/
def exponentPair (e₁ e₂ : ℕ) (s : Fin 2) : ℕ := if s = 0 then e₁ else e₂

@[simp] theorem exponentPair_zero (e₁ e₂ : ℕ) : exponentPair e₁ e₂ 0 = e₁ := by simp [exponentPair]

@[simp] theorem exponentPair_one (e₁ e₂ : ℕ) : exponentPair e₁ e₂ 1 = e₂ := by simp [exponentPair]

private theorem killHorizontals_pow_eq_of_not_used (T : Finset (Fin 2)) (s : Fin 2) (e : ℕ)
    (hT : s ∈ T → e = 0) :
    eraseHorizontal R (Fin 2) T ((X (s, false) : OrderedRing R (Fin 2)) ^ e) = X (s, false) ^ e := by
  by_cases h : s ∈ T
  · rw [hT h, pow_zero, map_one]
  · rw [map_pow, eraseHorizontal_horizontal, ite_eq_right h]

/-- If a component keeps all labels of positive exponent, the restricted
polynomial on its own section is unchanged by setting the other labels to zero. -/
theorem killHorizontals_sectionEval_basisPolynomial_self (f : Fin l → Fin 2) (e₁ e₂ : ℕ)
    (T : Finset (Fin 2)) (hT : ∀ s ∈ T, exponentPair e₁ e₂ s = 0) :
    eraseHorizontal R (Fin 2) T (sectionEval R (Fin 2) (Fin l) f (basisPolynomial R f e₁ e₂)) =
      sectionEval R (Fin 2) (Fin l) f (basisPolynomial R f e₁ e₂) := by
  have h₁ : 0 ∈ T → e₁ = 0 := fun h ↦ (exponentPair_zero e₁ e₂) ▸ hT _ h
  have h₂ : 1 ∈ T → e₂ = 0 := fun h ↦ (exponentPair_one e₁ e₂) ▸ hT _ h
  have hSign : eraseHorizontal R (Fin 2) T ((-1 : OrderedRing R (Fin 2)) ^ basisSignExponent f e₁ e₂) =
      (-1) ^ basisSignExponent f e₁ e₂ := by rw [map_pow, map_neg, map_one]
  have hDiff : eraseHorizontal R (Fin 2) T
      ((X (0, true) - X (1, true)) ^ basisVerticalDegree f e₁ e₂) =
        (X (0, true) - X (1, true)) ^ basisVerticalDegree f e₁ e₂ := by
    rw [map_pow, map_sub, eraseHorizontal_vertical, eraseHorizontal_vertical]
  rw [sectionEval_basisPolynomial_self]
  simp only [map_mul, hSign, hDiff, killHorizontals_pow_eq_of_not_used R T 0 e₁ h₁,
    killHorizontals_pow_eq_of_not_used R T 1 e₂ h₂]

/-- Outside the index range (98), the component with its own assignment and
all available labels killed witnesses that the basis element is not in `I(m,r,k)`. -/
theorem basisElement_notMem_arrangementIdeal_of_count_ge [IsDomain R]
    (f : Fin l → Fin 2) (e₁ e₂ m r k : ℕ)
    (hCard : m ≤ (labelPrefix 2 r \ usedLabels (exponentPair e₁ e₂) f k).card) :
    basisElement R f e₁ e₂ ∉ prefixArrangementIdeal R 2 l m r k := by
  let T := labelPrefix 2 r \ usedLabels (exponentPair e₁ e₂) f k
  have hDisjoint : Disjoint T (prefixImage f k) := by
    apply Finset.disjoint_left.mpr
    intro s hs hk
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_right _ hk)
  let c : ArrangementSection (Fin 2) (Fin l) m (labelPrefix 2 r) (labelPrefix l k) :=
    ⟨(f, T), Finset.sdiff_subset, hDisjoint, hCard⟩
  intro hBasis
  have hz := (mem_prefixArrangementIdeal_iff R _).mp hBasis c
  change eraseHorizontal R (Fin 2) T (restrict R (Fin 2) (Fin l) f (basisElement R f e₁ e₂)) = 0 at hz
  rw [restrict_basisElement, killHorizontals_sectionEval_basisPolynomial_self R f e₁ e₂ T] at hz
  · exact sectionEval_basisPolynomial_self_ne_zero R f e₁ e₂ hz
  · intro s hs
    by_contra! h
    exact (Finset.mem_sdiff.mp hs).2
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h⟩))

/-- Membership of an indexed element in `I(m,r,k)` forces Haiman's bound (98). -/
theorem count_lt_of_basisElement_mem_arrangementIdeal [IsDomain R]
    (f : Fin l → Fin 2) (e₁ e₂ m r k : ℕ)
    (h : basisElement R f e₁ e₂ ∈ prefixArrangementIdeal R 2 l m r k) :
    (labelPrefix 2 r \ usedLabels (exponentPair e₁ e₂) f k).card < m := by
  exact lt_of_not_ge fun hCard ↦ basisElement_notMem_arrangementIdeal_of_count_ge R f e₁ e₂ m r k hCard h

end QtSelection.Geometry.Polygraph.RankTwo
