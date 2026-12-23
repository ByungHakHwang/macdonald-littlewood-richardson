import QtSelection.LR.Horn.Spectra.SchubertPieriStageIncidenceTopology
import QtSelection.LR.Horn.Spectra.SchubertPieriChildRelativeEquation

/-!
# Regularity at an actual intermediate Pieri solution

An exact relative child gives the zero slice of its augmented
polynomial equations. Its strict derivative certificate transports
the intermediate local chart to the given geometric solution.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- A geometric solution at an exact and regular relative successor
belongs to an open local inverse chart of the intermediate incidence. -/
theorem exists_openPartialHomeomorph_at_schubertPieriStageIncidence
    (S₀ : Finset (Fin n)) (K L : Fin 3 → Finset (Fin n)) {S : Finset (Fin n)}
    (d : SchubertAdjacentPivot (K 1) S p)
    (a b b' : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
    (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))
    (hp : p ≤ n) (hS₀ : S₀.card = p) (hK : ∀ i, (K i).card = p)
    (ha : StrictAnti a) (hb : StrictAnti b) (hb' : StrictAnti b')
    (hSlots : ∀ i, d.s i = (b i).rev) (hSlots' : ∀ i, d.t i = (b' i).rev)
    (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (hBefore' : ∀ i < d.pivot, b' i = a i) (hShift' : a d.pivot < b' d.pivot)
    (k : Fin (j.val+1)) (hk : pieriTerminalPrefix j k = d.pivot)
    (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hi : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card)
    (hRef : S₀ = terminalSchubertReference n p) (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = K 2)
    (w : schubertPieriStageIncidenceSet L p a b j O l) (hw₀ : w.val.2.2 = 0)
    (hInv : ∀ i, (parameterFrameMatrix w.val.2.1 i).det ≠ 0)
    (hAt : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = S₀)
    (hExact : ∀ i, flagPosition ((grassmannianCoordinatePlane w.val.1).map
      (parameterFrameMatrix w.val.2.1 i).mulVecLin) (coordinateHead n) = K i)
    (hChild : ((((grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2.1 1).mulVecLin).map
          (pieriReverseRead n)) ⊓ pieriTail ℂ n (b' d.pivot).val) ⊓
        flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥)
    (hRegular : ∀ x : SchubertInvertibleParameters S₀ K,
      schubertPieriChildProjection S₀ K hK d.pivot O x.val = (w.val.2.1,0) →
        ∃ D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] (Frames n × (O → ℂ)),
          HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK d.pivot O)
            (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] (Frames n × (O → ℂ))) x.val) :
    ∃ V : OpenPartialHomeomorph (schubertPieriStageIncidenceSet L p a b j O l) (Frames n × ℂ),
      w ∈ V.source ∧ EqOn V (fun z : schubertPieriStageIncidenceSet L p a b j O l ↦ z.val.2) V.source := by
  let H := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm)
  let z : SchubertExactIncidence S₀ K p := ⟨(w.val.1,w.val.2.1),hInv,hAt,hExact⟩
  let x := H.symm z
  have hx : H x = z := H.apply_symm_apply _
  have hEq := schubertPieriChildProjection_eq_zeroSlice_iff_relativeMeet S₀ K hS₀ hK a b' ha hb' d.pivot
    hBefore' hShift' (fun i ↦ hSlots' i) O x
  dsimp only at hEq
  change schubertPieriChildProjection S₀ K hK d.pivot O x.val = ((H x).val.2,0) ↔
    ((((grassmannianCoordinatePlane (H x).val.1).map (parameterFrameMatrix (H x).val.2 1).mulVecLin).map
      (pieriReverseRead n)) ⊓ pieriTail ℂ n (b' d.pivot).val) ⊓
      flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥ at hEq
  rw [hx] at hEq
  have hAt' := hEq.mpr hChild
  obtain ⟨D,hD⟩ := hRegular x hAt'
  obtain ⟨V,⟨w',hw'V,hw'⟩,hV⟩ := exists_openPartialHomeomorph_schubertPieriStageIncidence
    S₀ K L d a b j O l e c hp hS₀ hK ha hb hSlots hBefore hShift k hk hc hAlign hSurvive hi hl
    x w.val.2.1 hInv hAt' D hD hRef h0 h1 h2
  have hwEq : w' = w := by
    apply Subtype.ext
    rw [hw',hx]
    exact Prod.ext rfl (Prod.ext rfl hw₀.symm)
  exact ⟨V,hwEq ▸ hw'V,hV⟩

end QtSelection.LR.Horn
