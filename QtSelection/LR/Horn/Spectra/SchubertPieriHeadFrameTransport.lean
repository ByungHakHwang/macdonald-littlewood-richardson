import QtSelection.LR.Horn.Spectra.SchubertPieriPencilTransport
import QtSelection.LR.Horn.Spectra.SchubertPieriTerminalHeadGauge

/-!
# Transport in head coordinates

The pencil shear acts on the middle frame without changing its head
flag. It converts the moving relative section to the stationary
relative condition at the prescribed coordinate hyperplane.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ

private theorem mem_coordinateHead_iff_reverse_tail (a : ℕ) (x : V n) :
    x ∈ coordinateHead n a ↔ pieriReverseRead n x ∈ pieriTail ℂ n (n-a) := by
  rw [coordinateHead,mem_flagCoordinateSubspace,mem_pieriTail]
  constructor
  · intro h i hi
    rw [pieriReverseRead_apply]
    apply h i.rev
    rw [mem_spectralPrefix]
    have hRev : i.rev.val = n-1-i.val := by rw [Fin.val_rev]; omega
    omega
  · intro h i hi
    rw [mem_spectralPrefix] at hi
    have hRev : i.rev.val = n-1-i.val := by rw [Fin.val_rev]; omega
    have hCut : i.rev.val < n-a := by omega
    simpa only [pieriReverseRead_apply,Fin.rev_rev] using h i.rev hCut

/-- The transport of an ordinary pencil member preserves the standard
head flag and realizes each normalized relative section in the new
head coordinates. -/
theorem exists_pieriPencil_headPreserving_transport (S : Finset (Fin n)) (j : Fin S.card)
    {t : ℂ} (ht : t ≠ 0) :
    ∃ e : V n ≃ₗ[ℂ] V n, (∀ a x, e x ∈ coordinateHead n a ↔ x ∈ coordinateHead n a) ∧
      ∀ a x, pieriReverseRead n x ∈ coordinatePieriSection S (pieriCoordinateCut S a) (j.val+1) t ↔
      pieriReverseRead n (e x) ∈ flagCoordinateSubspace (S.erase (position S j)) ⊓ pieriTail ℂ n a := by
  obtain ⟨g,hTail,hEval⟩ := exists_pieriPencil_tailPreserving_transport S j ht
  let rev := pieriReverseEquiv n
  let e := (rev.trans g).trans rev.symm
  have hConj (x : V n) : pieriReverseRead n (e x) = g (pieriReverseRead n x) := by
    change rev (rev.symm (g (rev x))) = g (rev x)
    rw [rev.apply_symm_apply]
  refine ⟨e,fun a x ↦ ?_,fun a x ↦ ?_⟩
  · rw [mem_coordinateHead_iff_reverse_tail,mem_coordinateHead_iff_reverse_tail,hConj,hTail]
  · rw [hConj]
    exact hEval a (pieriReverseRead n x)

end QtSelection.LR.Horn
