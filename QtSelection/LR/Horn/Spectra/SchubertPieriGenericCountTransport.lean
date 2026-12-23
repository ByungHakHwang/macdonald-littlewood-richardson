import QtSelection.LR.Horn.Spectra.SchubertPieriRetainedFrameTransport
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition
import QtSelection.LR.Horn.Spectra.CompactIncidenceLocalConservation

/-!
# Comparing the generic count and a conserved special count

A fixed nonzero scalar in a neighborhood of the special fibre leaves
an open slice of retained frames. The linear frame transport sends
that slice to an open set and hence meets any dense set on which the
stationary relative count is known.
-/

noncomputable section

open Filter Set Topology

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev supportOf {n p : ℕ} (a : Fin p → Fin n) (O : Finset (Fin n)) :=
  ((Finset.univ.image a) ∪ O)ᶜ

/-- Transport all solutions at a nonzero scalar to the coordinate
relative fibre with one more omitted row. -/
theorem exists_schubertPieriStageFiber_equiv_relative
    (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n) (j : Fin p)
    (O O' : Finset (Fin n)) (k : Fin (supportOf a O').card)
    (hRows : supportOf a O = (supportOf a O').erase (position (supportOf a O') k))
    {t : ℂ} (ht : t ≠ 0) :
    ∃ E : Frames n ≃L[ℂ] Frames n, ∀ x : Frames n,
      Nonempty (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O' (k.val+1)) (x,t) ≃
        schubertPieriRelativeFiber L a b j O (E x)) := by
  obtain ⟨E,hHead,hMeet⟩ := exists_schubertPieri_retainedFrame_transport (supportOf a O') k ht
  refine ⟨E,fun x ↦ ⟨Equiv.subtypeEquivRight fun w ↦ ?_⟩⟩
  have hM := hMeet x (grassmannianCoordinatePlane w) (b j).val
  rw [← hRows] at hM
  change ((w,x) ∈ headFlagIncidenceSet L p ∧ _) ↔ ((w,E x) ∈ headFlagIncidenceSet L p ∧ _)
  rw [hHead L p w x]
  refine and_congr_right fun _ ↦ hM.trans ?_
  rw [inf_comm (flagCoordinateSubspace (supportOf a O)) (pieriTail ℂ n (b j).val),← inf_assoc]

/-- A conserved count for the normalized pencil agrees with the count
on any dense family of stationary relative fibres. -/
theorem schubertPieriRelativeCount_eq_of_eventually_stageCount
    (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n) (j : Fin p)
    (O O' : Finset (Fin n)) (k : Fin (supportOf a O').card)
    (hRows : supportOf a O = (supportOf a O').erase (position (supportOf a O') k))
    (x₀ : Frames n) (m c : ℕ)
    (hLocal : ∀ᶠ z in 𝓝 (x₀,(0 : ℂ)), Nat.card
      (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O' (k.val+1)) z) = m)
    (D : Set (Frames n)) (hD : Dense D)
    (hCount : ∀ x ∈ D, Nat.card (schubertPieriRelativeFiber L a b j O x) = c) :
    c = m := by
  let C := schubertPieriStageIncidenceSet L p a b j O' (k.val+1)
  let P : Set (Frames n × ℂ) := {z | Nat.card (CompactIncidenceFiber C z) = m}
  have hP : P ∈ 𝓝 (x₀,(0 : ℂ)) := hLocal
  rw [nhds_prod_eq] at hP
  obtain ⟨X,hX,T,hT,hProd⟩ := Filter.mem_prod_iff.mp hP
  obtain ⟨V,hVT,hV,hV₀⟩ := mem_nhds_iff.mp hT
  obtain ⟨t,htNe,htV⟩ := (dense_compl_singleton (0 : ℂ)).exists_mem_open hV ⟨0,hV₀⟩
  have ht : t ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using htNe
  obtain ⟨E,hE⟩ := exists_schubertPieriStageFiber_equiv_relative L a b j O O' k hRows ht
  obtain ⟨U,hUX,hU,hU₀⟩ := mem_nhds_iff.mp hX
  have hImg : IsOpen ((fun x ↦ E x) '' U) := E.toHomeomorph.isOpenMap _ hU
  obtain ⟨y,hyD,hy⟩ := hD.exists_mem_open hImg ⟨E x₀,mem_image_of_mem _ hU₀⟩
  obtain ⟨x,hxU,rfl⟩ := hy
  have hHere : (x,t) ∈ P := hProd ⟨hUX hxU,hVT htV⟩
  exact (hCount (E x) hyD).symm.trans ((Nat.card_congr (hE x).some).symm.trans hHere)

end QtSelection.LR.Horn
