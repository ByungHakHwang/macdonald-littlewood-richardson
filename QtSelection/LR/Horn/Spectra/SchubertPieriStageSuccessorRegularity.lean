import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition
import QtSelection.LR.Horn.Spectra.SchubertPieriStagePointRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriRelativeRegularityOpen

/-!
# Local regularity supplied by a bounded relative successor

The successor word determines the adjacent pivot and the centered block
orders. Exact branch positions and its augmented derivative then give a
local chart for the full intermediate pencil at each geometric solution.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

variable {n p : ℕ}

theorem orderEmbOfFin_eq_pieriWordHeads (T : Finset (Fin n)) (hT : T.card = p)
    (c : Fin p → Fin n) (hc : StrictAnti c) (hWord : T = pieriWordHeadPositions c) :
    T.orderEmbOfFin hT = fun i ↦ (c i).rev := by
  symm
  apply Finset.orderEmbOfFin_unique hT
  · intro i
    rw [hWord]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · exact fun _ _ h ↦ Fin.rev_lt_rev.mpr (hc h)

/-- The successor triple has the same ranks as the parent. -/
theorem card_pieriStageChildPositions (L : Fin 3 → Finset (Fin n)) (hL : ∀ i, (L i).card = p)
    (c : Fin p → Fin n) (hc : StrictAnti c) (i : Fin 3) : (pieriStageChildPositions L c i).card = p := by
  by_cases hi : i = 1
  · subst i
    rw [pieriStageChildPositions_middle]
    exact card_pieriWordHeadPositions c hc
  · rw [pieriStageChildPositions,Function.update_of_ne hi]
    exact hL i

/-- An adjacent successor removes one ordinary frame variable. -/
theorem card_schubertFrameVariable_pieriStageChild_add_one
    (L : Fin 3 → Finset (Fin n)) (hL : ∀ i, (L i).card = p)
    (a b : Fin p → Fin n) (hb : StrictAnti b) (hWord : L 1 = pieriWordHeadPositions b)
    (j : Fin p) (s : PieriStageSuccessor a b j) (hp : p ≤ n) :
    Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (pieriStageChildPositions L s.val.1)) + 1 =
      Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) L) := by
  let c := s.val.1
  let k := s.val.2
  have hI := s.property.2.2.1
  have hc : StrictAnti c := fun _ _ h ↦ hI.strictAnti h
  have hStep : Fin.val ∘ c = pieriIncrement (Fin.val ∘ b) k := s.property.2.1
  have hDisp (i : Fin p) : (c i).val = (b i).val + if i = k then 1 else 0 := congrFun hStep i
  have hLe (i : Fin p) : b i ≤ c i := by
    apply Fin.le_def.mpr
    rw [hDisp]
    exact Nat.le_add_right _ _
  have hSum : ∑ i, ((c i).val - (b i).val) = 1 := by
    simp_rw [hDisp, Nat.add_sub_cancel_left]
    simp
  have hMiddle := card_pi_pieriWordHeadPositions_add_displacement b c hb hc hLe
  rw [hSum, ← hWord, ← pieriStageChildPositions_middle L c] at hMiddle
  have h0 : pieriStageChildPositions L c 0 = L 0 := Function.update_of_ne (by decide) _ _
  have h2 : pieriStageChildPositions L c 2 = L 2 := Function.update_of_ne (by decide) _ _
  have hK := card_pieriStageChildPositions L hL c hc
  change Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (pieriStageChildPositions L c)) + 1 = _
  simp only [card_schubertFrameVariable,card_terminalSchubertReference hp,hL,hK,Finset.card_compl,
    Fintype.card_fin,Fin.sum_univ_three,h0,h2]
  omega

/-- A relative successor with exact positions and regular retained
frame equations gives a regular point of the moving parent pencil. -/
theorem exists_openPartialHomeomorph_at_pieriStageSuccessor
    (L : Fin 3 → Finset (Fin n)) (hL : ∀ i, (L i).card = p)
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hWord : L 1 = pieriWordHeadPositions b)
    (j : Fin p) (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (l : ℕ) (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hi : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card) (hp : p ≤ n)
    (w : schubertPieriStageIncidenceSet L p a b j O l) (hw₀ : w.val.2.2 = 0)
    (hInv : ∀ i, (parameterFrameMatrix w.val.2.1 i).det ≠ 0)
    (s : PieriStageSuccessor a b j)
    (hChild : w.val.1 ∈ schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O w.val.2.1)
    (hAt : flagPosition (grassmannianCoordinatePlane w.val.1) (coordinateHead n) = terminalSchubertReference n p)
    (hExact : ∀ i, flagPosition ((grassmannianCoordinatePlane w.val.1).map
      (parameterFrameMatrix w.val.2.1 i).mulVecLin) (coordinateHead n) = pieriStageChildPositions L s.val.1 i)
    (hRegular : let K := pieriStageChildPositions L s.val.1
      let hK := card_pieriStageChildPositions L hL s.val.1 (fun _ _ h ↦ s.property.2.2.1.strictAnti h)
      let S := terminalSchubertReference n p
      ∀ x : SchubertFrameVariable S K → ℂ,
        schubertPieriChildProjection S K hK s.val.2 O x = (w.val.2.1,0) →
          ∃ D : (SchubertFrameVariable S K → ℂ) ≃L[ℂ] (Frames n × (O → ℂ)),
            HasStrictFDerivAt (schubertPieriChildProjection S K hK s.val.2 O)
              (D : (SchubertFrameVariable S K → ℂ) →L[ℂ] (Frames n × (O → ℂ))) x) :
    ∃ V : OpenPartialHomeomorph (schubertPieriStageIncidenceSet L p a b j O l) (Frames n × ℂ),
      w ∈ V.source ∧ EqOn V (fun z : schubertPieriStageIncidenceSet L p a b j O l ↦ z.val.2) V.source := by
  let c := s.val.1
  let k := s.val.2
  let K := pieriStageChildPositions L c
  let S := terminalSchubertReference n p
  have hI := s.property.2.2.1
  have hFirst' := s.property.2.2.2
  have hb : StrictAnti b := fun _ _ h ↦ hInter.strictAnti h
  have hc : StrictAnti c := fun _ _ h ↦ hI.strictAnti h
  let hK := card_pieriStageChildPositions L hL c hc
  let d₀ := schubertAdjacentPivot_of_pieriIncrement a b c hInter hI k s.property.2.1
  have hK₁ : K 1 = pieriWordHeadPositions c := pieriStageChildPositions_middle L c
  have hSmall : (K 1).orderEmbOfFin (hK 1) = fun i ↦ (c i).rev :=
    orderEmbOfFin_eq_pieriWordHeads (K 1) (hK 1) c hc hK₁
  have hLarge : (L 1).orderEmbOfFin (hL 1) = fun i ↦ (b i).rev :=
    orderEmbOfFin_eq_pieriWordHeads (L 1) (hL 1) b hb hWord
  have hSmall₀ := orderEmbOfFin_pieriWordHeadPositions c hc d₀.smallCard
  have hLarge₀ := orderEmbOfFin_pieriWordHeadPositions b hb d₀.largeCard
  let d : SchubertAdjacentPivot (K 1) (L 1) p := ⟨hK 1,hL 1,k,by
    rw [congrFun hSmall k,congrFun hLarge k]
    simpa only [show d₀.pivot = k from rfl,congrFun hSmall₀ k,congrFun hLarge₀ k] using d₀.adjacent,
    fun i hi ↦ by
      rw [congrFun hSmall i,congrFun hLarge i]
      simpa only [congrFun hSmall₀ i,congrFun hLarge₀ i] using d₀.unchanged i hi,
    fun i m him ↦ by
      rw [congrFun hSmall m,congrFun hLarge i]
      simpa only [congrFun hSmall₀ m,congrFun hLarge₀ i] using d₀.separated i m him⟩
  have hd : d.pivot = k := rfl
  have hSlots (i : Fin p) : d.s i = (b i).rev := congrFun hLarge i
  have hSlots' (i : Fin p) : d.t i = (c i).rev := congrFun hSmall i
  obtain ⟨q,hq⟩ := (mem_range_pieriTerminalPrefix_iff j d.pivot).mpr (hd.symm ▸ s.property.1)
  obtain ⟨e,E,hE,hAlign⟩ := exists_pieriStageBlockOrders q
  have hBefore (i : Fin p) (h : i < j) : b i = a i := Fin.ext (hFirst.2 i h).symm
  have hBefore' (i : Fin p) (h : i < d.pivot) : c i = a i := Fin.ext (hFirst'.2 i h).symm
  have hShift' : a d.pivot < c d.pivot := hd.symm ▸ hFirst'.1
  have h0 : L 0 = K 0 := (Function.update_of_ne (by decide) _ _).symm
  have h2 : L 2 = K 2 := (Function.update_of_ne (by decide) _ _).symm
  apply exists_openPartialHomeomorph_at_schubertPieriStageIncidence S K L d a b c j O l e E hp
    (card_terminalSchubertReference hp) hK ha hb hc hSlots hSlots' hBefore hFirst.1 hBefore' hShift'
    q hq hE hAlign hSurvive hi hl rfl h0 rfl h2 w hw₀ hInv hAt hExact
  · rw [hd]
    exact hChild.2
  · rw [hd]
    exact fun x hx ↦ hRegular x.val hx

end QtSelection.LR.Horn
