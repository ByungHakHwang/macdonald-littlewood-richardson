import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstWindow
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition

/-!
# The hard first successor on the Grassmannian

At saturation the available coordinates all precede the new first
pivot, and the relative first successor is empty.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- At saturation the actual relative first successor contains no plane. -/
theorem schubertPieriRelativeFiber_first_eq_empty_of_sat
    (L : Fin 3 → Finset (Fin n)) (a b c : Fin p → Fin n) (ha : StrictAnti a)
    (z j : Fin p) (hz : z.val = 0) (hzj : z < j)
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (hInc : Fin.val ∘ c = pieriIncrement (Fin.val ∘ b) z)
    (q : ℕ) (hq : q ≤ ((Finset.univ.image a)ᶜ).card) (hSat : n-1-(a z).val ≤ q) (x : Frames n) :
    let S := (Finset.univ.image a)ᶜ
    let O := pieriOmittedRows S (pieriCoordinateCut S ((a z).val+1)) q hq
    schubertPieriRelativeFiber (pieriStageChildPositions L c) a c z O x = ∅ := by
  dsimp only
  ext w
  constructor
  · intro hw
    have hZ : (c z).val = (b z).val+1 := by
      simpa only [Function.comp_apply,pieriIncrement,ite_true] using congrFun hInc z
    have hHead : b z = a z := Fin.ext (hFirst.2 z hzj).symm
    have hZero := pieriTail_inf_omittedPivotWindow_eq_bot_of_sat a ha z hz q hq hSat
    dsimp only at hZero
    have hMeet := hw.2
    rw [hZ,hHead,inf_assoc,hZero,inf_bot_eq] at hMeet
    exact (hMeet rfl).elim
  · intro hw
    exact (Set.notMem_empty _ hw).elim

end QtSelection.LR.Horn
