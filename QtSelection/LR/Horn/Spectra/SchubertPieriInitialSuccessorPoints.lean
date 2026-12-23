import QtSelection.LR.Horn.Spectra.SchubertPieriInitialFrameData
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialGenericFrames
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialPointRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialHardCoordinates
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialHardPoint

/-!
# Local inverse certificates for the initial successors

The standard omitted and pivot row orderings turn exact generic
successor certificates into local inverse charts of the actual
four-frame incidence.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ
private abbrev Reference (n p : ℕ) := terminalSchubertReference n p

/-- The relative initial successor fixes all its row and pivot charts
once the common row permutation has been chosen. -/
theorem exists_openPartialHomeomorph_at_initialRelativeSuccessor
    (hp : p ≤ n) (hp₀ : 0 < p) (hd : 0 < d)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (k : Fin p) (hStep : Fin.val ∘ b = pieriIncrement (Fin.val ∘ a) k)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) k)
    (O : Finset (Fin n)) (hO : Disjoint (Finset.univ.image a) O) (hCard : O.card = d-1)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding ↔
      i ∉ spectralPrefix n (n-p+1-d)) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    let K := initialPieriSuccessorPositions L b
    let S₀ := Reference n p
    let hK := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) b
      (fun _ _ h ↦ hInter.strictAnti h)
    ∀ (w : headFlagIncidenceSet L p)
      (_ : ∀ i, (parameterFrameMatrix w.val.2 i).det ≠ 0)
      (_ : parameterFrameMatrix w.val.2 2 = σ.permMatrix ℂ * parameterFrameMatrix w.val.2 1)
      (_ : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = S₀)
      (_ : ∀ i, flagPosition ((grassmannianCoordinatePlane w.val.1).map
        (parameterFrameMatrix (chevalleyDropRowFrame w.val.2) i).mulVecLin) (coordinateHead n) = K i)
      (_ : ((((grassmannianCoordinatePlane w.val.1).map (parameterFrameMatrix w.val.2 1).mulVecLin).map
        (pieriReverseRead n)) ⊓ pieriTail ℂ n (b k).val) ⊓
        flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥)
      (_ : ∀ x : SchubertFrameVariable S₀ K → ℂ,
        schubertPieriChildProjection S₀ K hK k O x = (chevalleyDropRowFrame w.val.2,0) →
        ∃ D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] (Frames 3 n × (O → ℂ)),
          HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK k O)
            (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] (Frames 3 n × (O → ℂ))) x),
    ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
      w ∈ V.source ∧ EqOn V (fun u : headFlagIncidenceSet L p ↦ u.val.2) V.source := by
  dsimp only
  intro w hInv hPerm hAt hExact hChild hRegular
  let L := schubertQuadrupleHeadIndices hp A B R C
  let K := initialPieriSuccessorPositions L b
  let S₀ := Reference n p
  have hb : StrictAnti b := fun _ _ h ↦ hInter.strictAnti h
  let hK := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) b hb
  have hSelf : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ a) := ⟨fun _ ↦ le_rfl,fun _ _ h ↦ ha h⟩
  let t : SchubertAdjacentPivot (K 1) (pieriWordHeadPositions a) p :=
    schubertAdjacentPivot_of_pieriIncrement a a b hSelf hInter k hStep
  have ht : t.pivot = k := rfl
  have hSmall (i : Fin p) : t.t i = (b i).rev :=
    congrFun (orderEmbOfFin_pieriWordHeadPositions b hb t.smallCard) i
  have hLarge (i : Fin p) : t.s i = (a i).rev :=
    congrFun (orderEmbOfFin_pieriWordHeadPositions a ha t.largeCard) i
  have hBefore (i : Fin p) (hi : i < t.pivot) : b i = a i := Fin.ext (hFirst.2 i (ht ▸ hi)).symm
  have hShift : a t.pivot < b t.pivot := ht.symm ▸ hFirst.1
  obtain ⟨c,hc⟩ := exists_initialPieriColumnOrder t.pivot
  let eBottom : Unit ⊕ O ≃ Fin d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_coe,Fintype.card_fin,hCard]
    omega)
  obtain ⟨e,hLeft,hGap,hExtra⟩ := exists_initialPieriOmittedRowCoordinates a ha.injective O hO σ hσ c eBottom
  have hAlign (i : Fin (p-1)) : σ (e (.inl i)).val = t.t (c (.inl i)) := by
    have hn : c (.inl i) ≠ t.pivot := by
      intro h
      have he : (Sum.inl i : Fin (p-1) ⊕ Unit) = .inr () := c.injective (h.trans hc.symm)
      cases he
    rw [← t.unchanged _ hn,hLarge]
    exact hLeft i
  have hGap' : σ (e (.inr (eBottom (.inl ())))).val = t.s t.pivot := by
    rw [hGap,hc,hLarge]
  have hOne : L 1 = pieriWordHeadPositions a := hSlots.symm
  apply exists_openPartialHomeomorph_at_initialRelativePieriPoint S₀ K L t a b ha hb hBefore hShift hSmall
    O e c eBottom σ hc hAlign hGap' hExtra hp hp₀ R hR (card_terminalSchubertReference hp) hK rfl
    rfl hOne rfl rfl w hInv hPerm hAt hExact
  · rw [ht]
    exact hChild
  · intro x hx
    rw [ht] at hx ⊢
    exact hRegular x.val hx

/-- A fitted hard initial word also has canonical row and gap orderings
in the common permuted row frame. -/
theorem exists_openPartialHomeomorph_at_initialHardSuccessor
    (hp : p ≤ n) (hp₀ : 0 < p) (hd : 0 < d)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (z : Fin p) (hz : z.val = 0) (hFit : (a z).val+(d-1)+1 < n)
    (O : Finset (Fin n)) (hO : ∀ i, i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val+(d-1))
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ∈ ((Finset.univ.image a) ∪ O).map Fin.revPerm.toEmbedding ↔
      i ∉ spectralPrefix n (n-p+1-d)) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    let b := pieriHardFirstWord a z (d-1) hFit
    let K := initialPieriSuccessorPositions L b
    let S₀ := Reference n p
    ∀ (w : headFlagIncidenceSet L p)
      (_ : ∀ i, (parameterFrameMatrix w.val.2 i).det ≠ 0)
      (_ : parameterFrameMatrix w.val.2 2 = σ.permMatrix ℂ * parameterFrameMatrix w.val.2 1)
      (_ : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = S₀)
      (_ : ∀ i, flagPosition ((grassmannianCoordinatePlane w.val.1).map
        (parameterFrameMatrix (chevalleyDropRowFrame w.val.2) i).mulVecLin) (coordinateHead n) = K i)
      (_ : ∀ x : SchubertFrameVariable S₀ K → ℂ,
        schubertFrameProjection S₀ K x = chevalleyDropRowFrame w.val.2 →
        ∃ D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] Frames 3 n,
          HasStrictFDerivAt (schubertFrameProjection S₀ K)
            (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] Frames 3 n) x),
      ∃ V : OpenPartialHomeomorph (headFlagIncidenceSet L p) (Frames 4 n),
        w ∈ V.source ∧ EqOn V (fun u : headFlagIncidenceSet L p ↦ u.val.2) V.source := by
  dsimp only
  intro w hInv hPerm hAt hExact hRegular
  let L := schubertQuadrupleHeadIndices hp A B R C
  let b := pieriHardFirstWord a z (d-1) hFit
  let K := initialPieriSuccessorPositions L b
  let S₀ := Reference n p
  let s (i : Fin p) := (a i).rev
  let t (i : Fin p) := (b i).rev
  have hb : StrictAnti b := strictAnti_pieriHardFirstWord a z hz (d-1) hFit ha
  let hK := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) b hb
  let T := (K 1).orderEmbOfFin (hK 1)
  have hT : T = t := orderEmbOfFin_pieriWordHeadPositions b hb (hK 1)
  have hShift : (b z).val = (a z).val+d := by
    rw [pieriHardFirstWord_self, Nat.add_assoc, Nat.sub_add_cancel hd]
  have hOther (i : Fin p) (hi : i ≠ z) : b i = a i := pieriHardFirstWord_of_ne a (d-1) hFit hi
  have hO' (i : Fin n) : i ∈ O ↔ a z < i ∧ i < b z := by
    rw [hO]
    have he : (b z).val = (a z).val+(d-1)+1 := pieriHardFirstWord_self a z (d-1) hFit
    change (_ ∧ _) ↔ (_ ∧ i.val < (b z).val)
    rw [he,Nat.lt_succ_iff]
  obtain ⟨c,hc⟩ := exists_initialPieriColumnOrder z
  obtain ⟨ρ,e,hAlign,hCol,hRow⟩ := exists_initialHardPieriRowCoordinates a b ha z hz hShift hd hOther O hO' σ hσ c hc
  let eGap : PieriPivotGap s t ≃ PieriPivotGap s T :=
    Equiv.subtypeEquivRight fun ij ↦ by rw [← congrFun hT ij.1]
  let ρ' := ρ.trans eGap
  have hAlign' (i : Fin (p-1)) : σ (e (.inl i)).val = T (c (.inl i)) := by
    rw [congrFun hT]
    exact hAlign i
  have hBounds := pieriHardFirstWord_headGapBounds a z hz (d-1) hFit ha
  have hLe (i : Fin p) : T i ≤ s i := (congrFun hT i).symm ▸ hBounds.1 i
  have hSep (i j : Fin p) (hij : i < j) : s i < T j := (congrFun hT j).symm ▸ hBounds.2 i j hij
  apply exists_openPartialHomeomorph_at_initialHardPieriPoint S₀ K L hK s
    (fun _ _ hij ↦ Fin.rev_lt_rev.mpr (ha hij)) hLe hSep hp hp₀ R hR (card_terminalSchubertReference hp) rfl
    rfl hSlots.symm rfl rfl e c σ ρ' hAlign' hCol hRow w hInv hPerm hAt hExact
  exact fun x hx ↦ hRegular x.val hx

end QtSelection.LR.Horn
