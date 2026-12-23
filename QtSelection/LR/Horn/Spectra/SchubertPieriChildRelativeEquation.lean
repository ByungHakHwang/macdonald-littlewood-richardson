import QtSelection.LR.Horn.Spectra.SchubertPieriChildRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriExactChildLine

/-!
# The exact relative child in its polynomial frame chart

The geometric relative condition becomes the zero slice of the
augmented child map at invertible exact frame parameters.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The relative intersection condition is exactly the zero frame
slice of the augmented child map. -/
theorem schubertPieriChildProjection_eq_zeroSlice_iff_relativeMeet
    (S₀ : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hS₀ : S₀.card = p)
    (hK : ∀ i, (K i).card = p)
    (a c : Fin p → Fin n) (ha : StrictAnti a) (hc : StrictAnti c) (k : Fin p)
    (hBefore : ∀ i < k, c i = a i) (hShift : a k < c k)
    (hSlots : ∀ i, (K 1).orderEmbOfFin (hK 1) i = (c i).rev)
    (O : Finset (Fin n)) (x : SchubertInvertibleParameters S₀ K) :
    let w := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm) x
    let W := (grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 1).mulVecLin
    schubertPieriChildProjection S₀ K hK k O x.val = (w.val.2,0) ↔
      (W.map (pieriReverseRead n) ⊓ pieriTail ℂ n (c k).val) ⊓
        flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥ := by
  dsimp only
  let E := schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm)
  let w := E x
  let W := (grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 1).mulVecLin
  let B := (schubertFrameImageColumnPolynomial S₀ K hK 1).map (MvPolynomial.eval x.val)
  let v (u : SchubertFreeEntry (K 1)) : SchubertFrameVariable S₀ K := Sum.inr ⟨1,Sum.inl u⟩
  have hRange : B.mulVecLin.range = W := range_eval_schubertFrameImageColumnPolynomial S₀ K hS₀ hK 1 x
  have hSlotsEq : (fun i ↦ (c i).rev) = (K 1).orderEmbOfFin (hK 1) := (funext hSlots).symm
  have hNorm : B.submatrix (fun i ↦ (c i).rev) id = 1 := by
    rw [hSlotsEq]
    exact eval_schubertCellColumnPolynomial_pivot (K 1) (hK 1) v x.val
  have hSupp (i : Fin p) (r : Fin n) (h : (c i).rev < r) : B r i = 0 :=
    eval_schubertCellColumnPolynomial_above (K 1) (hK 1) v x.val i r ((hSlots i).symm ▸ h)
  have hMeet := pieriExactChildMeet_iff_additionalColumnEntries_zero a c ha hc k hBefore hShift O B hNorm hSupp
  change schubertPieriChildProjection S₀ K hK k O x.val = (w.val.2,0) ↔
    (W.map (pieriReverseRead n) ⊓ pieriTail ℂ n (c k).val) ⊓
      flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥
  rw [← hRange,hMeet]
  constructor
  · intro h r hr
    exact congrFun (congrArg Prod.snd h) ⟨r,hr⟩
  · intro h
    apply Prod.ext
    · rfl
    · funext r
      exact h r.val r.property

end QtSelection.LR.Horn
