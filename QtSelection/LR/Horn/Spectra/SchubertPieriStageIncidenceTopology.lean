import QtSelection.LR.Horn.Spectra.SchubertPieriStageLocalTransport

/-!
# The full intermediate Pieri incidence

The exact positions of the retained flags and the smaller pivot chart
define an open part of the full moving intermediate incidence. Local
regularity of the normalized relative branch transports to the full
incidence by this open chart.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Base (n : ℕ) := Frames n × ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

/-- The normalized intermediate incidence with all three frames moving. -/
def schubertPieriStageIncidenceSet (L : Fin 3 → Finset (Fin n)) (p : ℕ)
    {q : ℕ} (a b : Fin q → Fin n) (j : Fin q) (O : Finset (Fin n)) (l : ℕ) : Set (Gr n p × Base n) :=
  {u | (u.1,u.2.1) ∈ headFlagIncidenceSet L p ∧
    (((grassmannianCoordinatePlane u.1).map (parameterFrameMatrix u.2.1 1).mulVecLin).map
      (pieriReverseRead n)) ⊓
      coordinatePieriSection ((Finset.univ.image a) ∪ O)ᶜ
        (pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val) l u.2.2 ≠ ⊥}

private abbrev StageInc (L : Fin 3 → Finset (Fin n)) (p : ℕ) (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ) :=
  schubertPieriStageIncidenceSet L p a b j O l

def schubertPieriStageForgetPencil (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
    (u : StageInc L p a b j O l) : headFlagIncidenceSet L p :=
  ⟨(u.val.1,u.val.2.1),u.property.1⟩

theorem continuous_schubertPieriStageForgetPencil (L : Fin 3 → Finset (Fin n))
    (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ) : Continuous (schubertPieriStageForgetPencil L a b j O l) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)).subtype_mk _

def schubertPieriStageRelativeOpen (L : Fin 3 → Finset (Fin n)) (T : Finset (Fin n)) :
    Set (headFlagIncidenceSet L p) :=
  {z | (∀ i, (parameterFrameMatrix z.val.2 i).det ≠ 0) ∧
    flagPosition (grassmannianCoordinatePlane z.val.1) (coordinateHead n) = terminalSchubertReference n p ∧
    flagPosition ((grassmannianCoordinatePlane z.val.1).map (parameterFrameMatrix z.val.2 0).mulVecLin)
      (coordinateHead n) = L 0 ∧
    flagPosition ((grassmannianCoordinatePlane z.val.1).map (parameterFrameMatrix z.val.2 2).mulVecLin)
      (coordinateHead n) = L 2 ∧
    GrassmannianPivotOpen T z.val.1 (parameterFrameMatrix z.val.2 1)}

theorem isOpen_schubertPieriStageRelativeOpen (L : Fin 3 → Finset (Fin n)) (T : Finset (Fin n)) (hp : p ≤ n) :
    IsOpen (schubertPieriStageRelativeOpen (p := p) L T) := by
  have hW : Continuous (fun z : headFlagIncidenceSet L p ↦ z.val.1) := continuous_fst.comp continuous_subtype_val
  have hF : Continuous (fun z : headFlagIncidenceSet L p ↦ z.val.2) := continuous_snd.comp continuous_subtype_val
  have hD := (isOpen_invertible_parameterFrames (n := n) (ρ := Fin 3)).preimage hF
  have hS := (isOpen_terminalCoordinatePosition n p hp).preimage hW
  have h₀ := isOpen_exactHeadFlagIncidenceAt L p 0
  have h₂ := isOpen_exactHeadFlagIncidenceAt L p 2
  have hT := (isOpen_grassmannianPivotOpen (r := p) T).preimage (hW.prodMk ((continuous_parameterFrameMatrix 1).comp hF))
  convert hD.inter (hS.inter (h₀.inter (h₂.inter hT))) using 1
  ext z
  simp only [schubertPieriStageRelativeOpen, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, ⟨h.1 0,h.2.2.1⟩, ⟨h.1 2,h.2.2.2.1⟩, h.2.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1.2, h.2.2.2.1.2, h.2.2.2.2⟩⟩

abbrev SchubertPieriStageOpen (L : Fin 3 → Finset (Fin n)) (T : Finset (Fin n))
    (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ) : Set (StageInc L p a b j O l) :=
  schubertPieriStageForgetPencil L a b j O l ⁻¹' schubertPieriStageRelativeOpen L T

theorem schubertPieriStageExactHead_of_position (F : Matrix (Fin n) (Fin n) ℂ) (hF : F.det ≠ 0)
    (W : Submodule ℂ (Fin n → ℂ)) (T : Finset (Fin n))
    (h : flagPosition (W.map F.mulVecLin) (coordinateHead n) = T) :
    ∀ k ≤ n, (T ∩ spectralPrefix n k).card ≤ Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap F.mulVecLin) := by
  intro k hk
  rw [finrank_inf_comap_frame_of_det F hF, finrank_inf_eq_card_flagPosition_prefix _ _
    (monotone_coordinateHead n) finrank_coordinateHead k hk, h]

variable (S₀ : Finset (Fin n)) (K L : Fin 3 → Finset (Fin n)) {S : Finset (Fin n)}
  (d : SchubertAdjacentPivot (K 1) S p) (a b : Fin p → Fin n) (j : Fin p) (O : Finset (Fin n)) (l : ℕ)
  (hRef : S₀ = terminalSchubertReference n p) (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = K 2)

private def toStageOpen (x : SchubertPieriStageNormalizedIncidence S₀ K d a b j O l) :
    SchubertPieriStageOpen L (K 1) a b j O l := by
  let z := x.val.1
  let w := z.val.1
  let y := z.val.2
  let W := grassmannianCoordinatePlane w
  have hDet := z.property.1
  have hPos0 : flagPosition (W.map (parameterFrameMatrix y 0).mulVecLin) (coordinateHead n) = L 0 :=
    (z.property.2.2.1 0 (by decide)).trans h0.symm
  have hPos2 : flagPosition (W.map (parameterFrameMatrix y 2).mulVecLin) (coordinateHead n) = L 2 :=
    (z.property.2.2.1 2 (by decide)).trans h2.symm
  have hInc : (w,y) ∈ headFlagIncidenceSet L p := by
    intro i k hk
    fin_cases i
    · exact schubertPieriStageExactHead_of_position _ (hDet 0) W _ hPos0 k hk
    · change (L 1 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
        ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix y 1).mulVecLin)
      rw [h1, finrank_inf_comap_frame_of_det _ (hDet 1)]
      exact z.property.2.2.2.1 k hk
    · exact schubertPieriStageExactHead_of_position _ (hDet 2) W _ hPos2 k hk
  exact ⟨⟨(w,(y,x.val.2)),hInc,x.property⟩, hDet, z.property.2.1.trans hRef, hPos0, hPos2, z.property.2.2.2.2⟩

private def fromStageOpen (x : SchubertPieriStageOpen L (K 1) a b j O l) :
    SchubertPieriStageNormalizedIncidence S₀ K d a b j O l := by
  let w := x.val.val.1
  let y := x.val.val.2.1
  let W := grassmannianCoordinatePlane w
  have hDet : ∀ i, (parameterFrameMatrix y i).det ≠ 0 := x.property.1
  have hWeak : CoordinateHeadSchubertIncidence S (W.map (parameterFrameMatrix y 1).mulVecLin) := by
    intro k hk
    rw [← finrank_inf_comap_frame_of_det _ (hDet 1), ← h1]
    exact x.val.property.1 1 k hk
  let z : SchubertAdjacentFrameIncidence S₀ K (1 : Fin 3) d :=
    ⟨(w,y),hDet,x.property.2.1.trans hRef.symm,by
      intro i hi
      fin_cases i
      · exact x.property.2.2.1.trans h0
      · exact (hi rfl).elim
      · exact x.property.2.2.2.1.trans h2,
      hWeak,x.property.2.2.2.2⟩
  exact ⟨(z,x.val.val.2.2),x.val.property.2⟩

/-- The intermediate branch chart is an open subspace of the full
normalized intermediate incidence. -/
def schubertPieriStageOpenHomeomorph :
    SchubertPieriStageNormalizedIncidence S₀ K d a b j O l ≃ₜ SchubertPieriStageOpen L (K 1) a b j O l := by
  let f := toStageOpen S₀ K L d a b j O l hRef h0 h1 h2
  let g := fromStageOpen S₀ K L d a b j O l hRef h0 h1 h2
  have hF : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hA : Continuous (fun z : SchubertPieriStageNormalizedIncidence S₀ K d a b j O l ↦ z.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact (continuous_fst.comp hA).prodMk ((continuous_snd.comp hA).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have hG : Continuous g := by
    apply Continuous.subtype_mk
    have hX : Continuous (fun z : SchubertPieriStageOpen L (K 1) a b j O l ↦ z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((continuous_fst.comp hX).prodMk ((continuous_fst.comp continuous_snd).comp hX)).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_snd).comp hX)
  exact {
    toFun := f
    invFun := g
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := hF
    continuous_invFun := hG }

/-- The actual full intermediate pencil projects locally
homeomorphically at every regular relative successor in this chart. -/
theorem exists_openPartialHomeomorph_schubertPieriStageIncidence
    {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin (j.val+1)) (c : Fin m ⊕ Unit ≃ Fin (j.val+1))
    (hp : p ≤ n) (hS₀ : S₀.card = p) (hK : ∀ i, (K i).card = p)
    (ha : StrictAnti a) (hb : StrictAnti b) (hSlots : ∀ i, d.s i = (b i).rev)
    (hBefore : ∀ i < j, b i = a i) (hShift : a j < b j)
    (k : Fin (j.val+1)) (hk : pieriTerminalPrefix j k = d.pivot)
    (hc : c (.inr ()) = k) (hAlign : ∀ i, e (.inl i) = c (.inl i))
    (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hi : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card)
    (x : SchubertInvertibleParameters S₀ K) (y : Frames n)
    (hy : ∀ i, (parameterFrameMatrix y i).det ≠ 0)
    (hAt : schubertPieriChildProjection S₀ K hK d.pivot O x.val = (y,0))
    (D : (SchubertFrameVariable S₀ K → ℂ) ≃L[ℂ] (Frames n × (O → ℂ)))
    (hD : HasStrictFDerivAt (schubertPieriChildProjection S₀ K hK d.pivot O)
      (D : (SchubertFrameVariable S₀ K → ℂ) →L[ℂ] (Frames n × (O → ℂ))) x.val)
    (hRef : S₀ = terminalSchubertReference n p) (h0 : L 0 = K 0) (h1 : L 1 = S) (h2 : L 2 = K 2) :
    ∃ V : OpenPartialHomeomorph (StageInc L p a b j O l) (Base n),
      (∃ w ∈ V.source, w.val =
        ((schubertExactIncidenceHomeomorph S₀ K hS₀ (fun i ↦ (hK i).trans hS₀.symm) x).val.1,(y,0))) ∧
      EqOn V (fun w : StageInc L p a b j O l ↦ w.val.2) V.source := by
  obtain ⟨U,⟨z,hzU,hz⟩,hU⟩ := exists_openPartialHomeomorph_schubertPieriStageNormalizedIncidence
    S₀ K d a b j O l hS₀ hK e c ha hb hSlots hBefore hShift k hk hc hAlign hSurvive hi hl x y hy hAt D hD
  let X := SchubertPieriStageNormalizedIncidence S₀ K d a b j O l
  let Y := SchubertPieriStageOpen L (K 1) a b j O l
  let T := schubertPieriStageOpenHomeomorph S₀ K L d a b j O l hRef h0 h1 h2
  let E : (Set.univ : Set X) ≃ₜ Y := (Homeomorph.Set.univ X).trans T
  have hO : IsOpen Y := (isOpen_schubertPieriStageRelativeOpen L (K 1) hp).preimage (continuous_schubertPieriStageForgetPencil L a b j O l)
  let z₀ : (Set.univ : Set X) := ⟨z,Set.mem_univ _⟩
  obtain ⟨V,hV,hVeq⟩ := exists_openPartialHomeomorph_of_open_subtype_homeomorph isOpen_univ hO E
    (fun w : X ↦ (w.val.1.val.2,w.val.2)) (fun w : StageInc L p a b j O l ↦ w.val.2)
    (fun _ ↦ rfl) z₀ U hzU hU
  refine ⟨V,⟨(E z₀).val,hV,?_⟩,hVeq⟩
  change (z.val.1.val.1,(z.val.1.val.2,z.val.2)) = _
  rw [hz]
  apply Prod.ext
  · exact schubertChevalleyParameterHomeomorph_plane S₀ K 1 d hS₀ hK (x,0)
  · apply Prod.ext
    · rw [schubertChevalleyParameterHomeomorph_frame,schubertChevalleyFrameProjection_zero]
      exact congrArg (fun u : Frames n × (O → ℂ) ↦ u.1) hAt
    · rfl

end QtSelection.LR.Horn
