import QtSelection.LR.Horn.Spectra.SchubertPieriOmittedRows
import QtSelection.LR.Horn.Spectra.SchubertPieriPencilTransport

/-!
# The deleted pivot and its cut in successive Pieri supports

The ordered omitted window drops a unique pivot between consecutive
supports. In the fitting case its position is an ambient coordinate
above the greatest original pivot; at saturation all coordinates
retained after deletion precede the deleted pivot.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The actual dropped coordinate, with its position in the earlier
support and the cut values needed for the normalized pencil. -/
theorem exists_pieriOmittedStep (S : Finset (Fin n)) (a : Fin n)
    (hAbove : ∀ x, a < x → x ∈ S) (q : ℕ) (hq : q+1 ≤ S.card) :
    let j₀ := pieriCoordinateCut S (a.val+1)
    let U := S \ pieriOmittedRows S j₀ q (q.le_succ.trans hq)
    let V := S \ pieriOmittedRows S j₀ (q+1) hq
    ∃ j : Fin U.card,
      V = U.erase (position U j) ∧
      (q+1 ≤ n-1-a.val → (position U j).val = a.val+q+1) ∧
      (n-1-a.val ≤ q+1 → ∀ x ∈ V, x < position U j) ∧
      (∀ x : Fin n, x ≤ position U j → pieriCoordinateCut U x.val < j.val+1) := by
  dsimp only
  let j₀ := pieriCoordinateCut S (a.val+1)
  let O := pieriOmittedRows S j₀ q (q.le_succ.trans hq)
  let O' := pieriOmittedRows S j₀ (q+1) hq
  let U := S \ O
  let V := S \ O'
  obtain ⟨z,hz,hzO,hEq⟩ := exists_pieriOmittedRows_succ_eq_insert S j₀ q hq
  change O' = insert z O at hEq
  have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨hz,hzO⟩
  have hzO' : z ∈ O' := by rw [hEq]; exact Finset.mem_insert_self z O
  have hR : z ∈ Set.range (U.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hzU
  obtain ⟨j,hJ⟩ := hR
  have hPos : position U j = z := hJ
  refine ⟨j,?_,?_,?_,?_⟩
  · change V = U.erase (position U j)
    rw [hPos,show V = S \ O' from rfl,hEq]
    ext x
    simp only [U,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,not_or]
    tauto
  · intro hFit
    change (position U j).val = _
    rw [hPos]
    obtain ⟨hzAbove,hzB⟩ := (mem_pieriOmittedRows_iff_of_fit S a hAbove (q+1) hq hFit z).mp hzO'
    have hzN : ¬ z.val ≤ a.val+q := fun hLe ↦ hzO ((mem_pieriOmittedRows_iff_of_fit S a hAbove q
      (q.le_succ.trans hq) (q.le_succ.trans hFit) z).mpr ⟨hzAbove,hLe⟩)
    exact le_antisymm hzB (Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hzN))
  · intro hSat x hx
    change x < position U j
    rw [hPos]
    exact lt_of_mem_pieriOmittedRows_of_sat S a hAbove (q+1) hq hSat hx hzO'
  · intro x hx
    change pieriCoordinateCut U x.val < j.val+1
    have h := monotone_pieriCoordinateCut U (show x.val ≤ (position U j).val from hx)
    have hCut : pieriCoordinateCut U (position U j).val = j.val := card_filter_lt_position U j
    change pieriCoordinateCut U x.val ≤ pieriCoordinateCut U (position U j).val at h
    rw [hCut] at h
    exact Nat.lt_succ_of_le h

/-- If every surviving coordinate lies before the cut, the supported
tail is zero. -/
theorem flagCoordinateSubspace_inf_pieriTail_eq_bot (S : Finset (Fin n)) (a : ℕ)
    (hS : ∀ i ∈ S, i.val < a) : flagCoordinateSubspace S ⊓ pieriTail ℂ n a = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  funext i
  by_cases hi : i ∈ S
  · exact (mem_pieriTail ℂ).mp hx.2 i (hS i hi)
  · exact (mem_flagCoordinateSubspace S x).mp hx.1 i hi

end QtSelection.LR.Horn
