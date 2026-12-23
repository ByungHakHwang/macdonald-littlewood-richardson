import QtSelection.LR.Horn.Spectra.SchubertPieriChildRelativeEquation
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition

/-!
# Exact Schubert relative fibres as polynomial zero slices

Once the base frame and all three moving positions are exact, the
ordinary parameter chart identifies relative incidences with the zero
slice of the augmented child map.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- The actual relative fibre has an equivalence to the zero slice
when every solution has the indicated exact positions. -/
def schubertPieriRelativeFiberEquiv_zeroSlice
    (S : Finset (Fin n)) (K : Fin 3 → Finset (Fin n)) (hS : S.card = p)
    (hK : ∀ i, (K i).card = p)
    (a c : Fin p → Fin n) (ha : StrictAnti a) (hc : StrictAnti c) (k : Fin p)
    (hBefore : ∀ i < k, c i = a i) (hShift : a k < c k)
    (hSlots : ∀ i, (K 1).orderEmbOfFin (hK 1) i = (c i).rev)
    (O : Finset (Fin n)) (y : Frames n) (hInv : ∀ j, (parameterFrameMatrix y j).det ≠ 0)
    (hExact : ∀ w ∈ schubertPieriRelativeFiber K a c k O y,
      flagPosition (grassmannianCoordinatePlane w) (coordinateHead n) = S ∧
        ∀ j, flagPosition ((grassmannianCoordinatePlane w).map (parameterFrameMatrix y j).mulVecLin)
          (coordinateHead n) = K j) :
    {x : SchubertFrameVariable S K → ℂ // schubertPieriChildProjection S K hK k O x = (y,0)} ≃
      schubertPieriRelativeFiber K a c k O y := by
  let E := schubertExactIncidenceHomeomorph S K hS (fun j ↦ (hK j).trans hS.symm)
  let X := {x : SchubertFrameVariable S K → ℂ // schubertPieriChildProjection S K hK k O x = (y,0)}
  have hProj (z : X) : schubertFrameProjection S K z.val = y := congrArg Prod.fst z.property
  let into (z : X) : SchubertInvertibleParameters S K :=
    ⟨z.val,fun j ↦ by rw [hProj z]; exact hInv j⟩
  have hFrame (z : X) : (E (into z)).val.2 = y := hProj z
  have hMeet (x : SchubertInvertibleParameters S K) :
      schubertPieriChildProjection S K hK k O x.val = ((E x).val.2,0) ↔
      ((((grassmannianCoordinatePlane (E x).val.1).map (parameterFrameMatrix (E x).val.2 1).mulVecLin).map
        (pieriReverseRead n) ⊓ pieriTail ℂ n (c k).val) ⊓
        flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ) ≠ ⊥ :=
    schubertPieriChildProjection_eq_zeroSlice_iff_relativeMeet S K hS hK a c ha hc k hBefore hShift hSlots O x
  let f (z : X) : schubertPieriRelativeFiber K a c k O y := by
    let w := E (into z)
    have hW : w.val.2 = y := hFrame z
    refine ⟨w.val.1,?_,?_⟩
    · intro j l hl
      let W := grassmannianCoordinatePlane w.val.1
      have hpos : flagPosition (W.map (parameterFrameMatrix y j).mulVecLin) (coordinateHead n) = K j :=
        hW ▸ w.property.2.2 j
      change (K j ∩ spectralPrefix n l).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead n l).comap (parameterFrameMatrix y j).mulVecLin)
      rw [finrank_inf_comap_frame_of_det _ (hInv j),
        finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead l hl,hpos]
    · have hZero : schubertPieriChildProjection S K hK k O (into z).val = (w.val.2,0) :=
        hW.symm ▸ z.property
      have hRel := (hMeet (into z)).mp hZero
      rw [hFrame z] at hRel
      exact hRel
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro z z' h
    apply Subtype.ext
    have he : E (into z) = E (into z') := by
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val h) ((hFrame z).trans (hFrame z').symm)
    exact congrArg (fun u : SchubertInvertibleParameters S K ↦ u.val) (E.injective he)
  · intro w
    let q : SchubertExactIncidence S K p := ⟨(w.val,y),hInv,hExact w.val w.property⟩
    let x := E.symm q
    have hQ : E x = q := E.apply_symm_apply _
    have hZero : schubertPieriChildProjection S K hK k O x.val = (y,0) := by
      have h := hMeet x
      rw [hQ] at h
      exact h.mpr w.property.2
    refine ⟨⟨x.val,hZero⟩,Subtype.ext ?_⟩
    have hInto : into ⟨x.val,hZero⟩ = x := Subtype.ext rfl
    change (E (into ⟨x.val,hZero⟩)).val.1 = w.val
    rw [hInto,hQ]

end QtSelection.LR.Horn
