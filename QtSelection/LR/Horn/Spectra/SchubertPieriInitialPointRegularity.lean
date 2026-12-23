import QtSelection.LR.Horn.Spectra.SchubertPieriInitialLocalTransport
import QtSelection.LR.Horn.Spectra.SchubertPieriChildRelativeEquation

/-!
# Regularity at an initial relative Pieri point

A plane in an exact relative successor determines the ordinary chart
parameter, and the row equation supplies one added gap. An invertible
augmented derivative of the successor gives a local inverse at that
actual four-flag point.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m d : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ

/-- At a regular exact one-step relative successor, the projection of
the actual four-flag incidence has a local inverse at the given point. -/
theorem exists_openPartialHomeomorph_at_initialRelativePieriPoint
    (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (L : Fin 4 → Finset (Fin n))
    {S : Finset (Fin n)} (t : SchubertAdjacentPivot (K 1) S p)
    (a b : Fin p → Fin n) (ha : StrictAnti a) (hb : StrictAnti b)
    (hBefore : ∀ i < t.pivot, b i = a i) (hShift : a t.pivot < b t.pivot)
    (hSlots : ∀ i, t.t i = (b i).rev) (O : Finset (Fin n))
    (e : Fin m ⊕ Fin d ≃ PieriOmittedRow n (n-p+1-d)) (c : Fin m ⊕ Unit ≃ Fin p)
    (r : Unit ⊕ O ≃ Fin d) (σ : Equiv.Perm (Fin n))
    (hc : c (.inr ()) = t.pivot)
    (hAlign : ∀ i : Fin m, σ (e (.inl i)).val = t.t (c (.inl i)))
    (hGap : σ (e (.inr (r (.inl ())))).val = t.s t.pivot)
    (hExtra : ∀ j : O, σ (e (.inr (r (.inr j)))).val = j.val.rev)
    (hp : p ≤ n) (hp₀ : 0 < p) (R : SchubertLabel n p) (hR : R.val = rowShape d)
    (hS₀ : S₀.card = p) (hK : ∀ i, (K i).card = p) (hRef : S₀ = terminalSchubertReference n p)
    (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = schubertLabelSlots hp (schubertLabelDual hp R)) (h3 : L 3 = K 2)
    (w : headFlagIncidenceSet L p) (hInv : ∀ i, (parameterFrameMatrix w.val.2 i).det ≠ 0)
    (hPerm : parameterFrameMatrix w.val.2 2 = σ.permMatrix ℂ * parameterFrameMatrix w.val.2 1)
    (hAt : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = S₀)
    (hExact : ∀ i, flagPosition ((grassmannianCoordinatePlane w.val.1).map
      (parameterFrameMatrix (chevalleyDropRowFrame w.val.2) i).mulVecLin) (coordinateHead n) = K i)
    (hChild : ((((grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 1).mulVecLin).map
          (pieriReverseRead n)) ⊓ pieriTail ℂ n (b t.pivot).val) ⊓
        flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥)
    (hRegular : ∀ x : SchubertInvertibleParameters S₀ K,
      schubertPieriChildProjection S₀ K hK t.pivot O x.val = (chevalleyDropRowFrame w.val.2,0) →
        ∃ D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] (Frames 3 n × (O → ℂ)),
          HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK t.pivot O)
            (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] (Frames 3 n × (O → ℂ))) x.val) :
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      w ∈ V.source ∧ EqOn V (fun z : headFlagIncidenceSet L p ↦ z.val.2) V.source := by
  let y := w.val.2
  let H := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm)
  have hInv' (i : Fin 3) : (parameterFrameMatrix (chevalleyDropRowFrame y) i).det ≠ 0 := by
    fin_cases i
    · exact hInv 0
    · exact hInv 1
    · exact hInv 3
  let z : SchubertExactIncidence S₀ K p := ⟨(w.val.1,chevalleyDropRowFrame y),hInv',hAt,hExact⟩
  let x := H.symm z
  have hx : H x = z := H.apply_symm_apply _
  have hEq := schubertPieriChildProjection_eq_zeroSlice_iff_relativeMeet S₀ K hS₀ hK a b ha hb t.pivot
    hBefore hShift (fun i ↦ hSlots i) O x
  dsimp only at hEq
  change schubertPieriChildProjection S₀ K hK t.pivot O x.val = ((H x).val.2,0) ↔
    ((((grassmannianCoordinatePlane (H x).val.1).map (parameterFrameMatrix (H x).val.2 1).mulVecLin).map
      (pieriReverseRead n)) ⊓ pieriTail ℂ n (b t.pivot).val) ⊓
        flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥ at hEq
  rw [hx] at hEq
  have hAt' : schubertPieriChildProjection S₀ K hK t.pivot O x.val = (chevalleyDropRowFrame y,0) :=
    hEq.mpr hChild
  obtain ⟨D,hD⟩ := hRegular x hAt'
  obtain ⟨U,⟨u,hu,hU⟩,hEqU⟩ := exists_openPartialHomeomorph_schubertPieriInitialAnalyticIncidence
    S₀ K hK t e c O r σ hc hAlign hGap hExtra x.val y (hInv 1) hPerm hAt' D hD
  have hBlock : (schubertPieriInitialRowMatrix S₀ K hK t e c u.val).toBlocks₁₁.det ≠ 0 := by
    rw [hu,schubertPieriInitialRowMatrix,hPerm]
    rw [(pieri_initial_row_residual_at_permutedFrame e c σ (parameterFrameMatrix y 1)
      (schubertPieriStageShiftedColumns S₀ K hK t (x.val,0)) t.t
      (schubertPieriStageShiftedColumns_pivot S₀ K hK t _) hAlign).1]
    exact pow_ne_zero _ (hInv 1)
  have hInvU : ∀ j, (parameterFrameMatrix u.val.2 j).det ≠ 0 := by
    rw [hu]
    exact hInv
  obtain ⟨V,⟨v,hV,hv⟩,hEqV⟩ := exists_openPartialHomeomorph_schubertPieriInitialIncidence
    S₀ K hK t e c hS₀ L hp hp₀ R hR hRef h0 h1 h2 h3 u hInvU hBlock U hU
    (fun q _ ↦ congrFun hEqU q)
  have he : v = w := by
    apply Subtype.ext
    rw [hv,schubertChevalleyParameterHomeomorph_plane]
    have hPar (h : ∀ j, (parameterFrameMatrix (schubertFrameProjection S₀ K u.val.1.1) j).det ≠ 0) :
        (⟨u.val.1.1,h⟩ : SchubertInvertibleParameters S₀ K) = x := by
      apply Subtype.ext
      exact congrArg (fun u : ((SchubertFrameVariable S₀ K → ℂ) × ℂ) × Frames 4 n ↦ u.1.1) hu
    rw [hPar _,hx]
    have hy : u.val.2 = w.val.2 := congrArg
      (fun q : ((SchubertFrameVariable S₀ K → ℂ) × ℂ) × Frames 4 n ↦ q.2) hu
    change (w.val.1,u.val.2) = w.val
    rw [hy]
  exact ⟨V,he ▸ hV,hEqV⟩

end QtSelection.LR.Horn
