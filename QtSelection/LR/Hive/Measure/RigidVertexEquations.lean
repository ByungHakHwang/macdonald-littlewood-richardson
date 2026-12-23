import QtSelection.LR.Hive.Measure.RigidVertexTransfer

/-!
# Transfer equations at a vertex with a missing half-edge

Once one incident half-edge is absent, all local balance conditions can
be written as copying equal densities or adding two positive densities.
This also characterizes the signed supported directions at that vertex.
-/

namespace QtSelection.LR.Hive.Measure.VertexHalfEdge

variable {ι : Type*}

/-- A signed density on the base support is balanced at a vertex with a
missing half-edge if it respects all equal-density transfers and the
local two-input addition equations. -/
theorem balanced_of_transfer_equations {w v : VertexHalfEdge ι → ℝ}
    (hBalance : Balanced w) (hNonneg : ∀ e, 0 ≤ w e)
    (hSupport : ∀ e, w e = 0 → v e = 0) (hMissing : ∃ e, w e = 0)
    (hCopy : ∀ e f, Transfers w e f → w e = w f → v e = v f)
    (hAdd : ∀ e g f, Transfers w e f → Transfers w g f → e.1 ≠ g.1 → e.2 ≠ g.2 →
      0 < w e → 0 < w g → w f = w e + w g → v f = v e + v g) : Balanced v := by
  obtain ⟨⟨s, k⟩, hk⟩ := hMissing
  have hBase (i : ι) : w (!s, i) = w (s, i) + w (!s, k) := by
    have he := hBalance i k
    cases s <;> simp only [Bool.not_false, Bool.not_true] at hk he ⊢ <;> linarith only [hk, he]
  have hFlux (i : ι) : v (!s, i) = v (s, i) + v (!s, k) := by
    by_cases hi : i = k
    · subst i
      rw [hSupport _ hk, zero_add]
    have hSigns : s ≠ (!s) := by cases s <;> decide
    have hStraight : Transfers w (s, i) (!s, i) := by
      exact Or.inr ⟨hSigns, rfl, k, Ne.symm hi, hk⟩
    by_cases hOpposite : w (!s, k) = 0
    · have hEqual : w (s, i) = w (!s, i) := by rw [hBase i, hOpposite, add_zero]
      rw [hSupport _ hOpposite, add_zero, hCopy _ _ hStraight hEqual]
    have hFromMissing : Transfers w (!s, k) (!s, i) := by
      refine Or.inl ⟨rfl, Ne.symm hi, ?_⟩
      simpa only [Bool.not_not] using hk
    by_cases hSource : w (s, i) = 0
    · have hEqual : w (!s, k) = w (!s, i) := by rw [hBase i, hSource, zero_add]
      rw [hSupport _ hSource, zero_add, hCopy _ _ hFromMissing hEqual]
    exact hAdd _ _ _ hStraight hFromMissing hSigns hi
      (lt_of_le_of_ne (hNonneg _) (Ne.symm hSource))
      (lt_of_le_of_ne (hNonneg _) (Ne.symm hOpposite)) (hBase i)
  intro i j
  have hI := hFlux i
  have hJ := hFlux j
  cases s <;> simp only [Bool.not_false, Bool.not_true] at hI hJ <;> linarith only [hI, hJ]

end QtSelection.LR.Hive.Measure.VertexHalfEdge
