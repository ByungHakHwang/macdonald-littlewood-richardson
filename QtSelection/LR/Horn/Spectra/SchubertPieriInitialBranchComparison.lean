import QtSelection.LR.Horn.Spectra.SchubertPieriInitialCount
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialFirstBranch
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition

/-!
# Comparing initial branches with retained-frame fibres

A relative branch is the same incidence as the successor used at the
next pencil stage. A hard first branch is the unchanged pair of
retained conditions together with its hard shifted head word.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ
private abbrev Vec (n : ℕ) := Fin n → ℂ

/-- The labels of the three frame conditions for a successor of the
initial four-frame incidence. -/
def initialPieriSuccessorPositions (L : Fin 4 → Finset (Fin n)) (b : Fin p → Fin n) :
    Fin 3 → Finset (Fin n) :=
  ![L 0, pieriWordHeadPositions b, L 3]

private abbrev InitialRead (x : Frames 3 n) (W : Submodule ℂ (Vec n)) :=
  (W.map (parameterFrameMatrix x 1).mulVecLin).map (pieriReverseRead n)

private abbrev lineIn (a : Fin p → Fin n) (O : Finset (Fin n)) (x : Frames 3 n)
    (k : ℕ) (W : Submodule ℂ (Vec n)) :=
  (InitialRead x W ⊓ pieriTail ℂ n k) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥

private theorem initialPieriHeads_iff
    (L : Fin 4 → Finset (Fin n)) (b : Fin p → Fin n) (hb : StrictAnti b)
    (x : Frames 3 n) (hF : (parameterFrameMatrix x 1).det ≠ 0) (W : Submodule ℂ (Vec n)) :
    (∀ j k, k ≤ n → (initialPieriSuccessorPositions L b j ∩ spectralPrefix n k).card ≤
      Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x j).mulVecLin)) ↔
      (∀ k ≤ n, (L 0 ∩ spectralPrefix n k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x 0).mulVecLin)) ∧
      (∀ k ≤ n, (L 3 ∩ spectralPrefix n k).card ≤
        Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x 2).mulVecLin)) ∧
      ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(InitialRead x W ⊓ pieriTail ℂ n (b i).val) := by
  have hTail := pieriTailBounds_iff_headFrameBounds b hb W (parameterFrameMatrix x 1) hF
  constructor
  · intro h
    exact ⟨h 0,h 2,hTail.mpr (h 1)⟩
  · rintro ⟨h0,h2,h1⟩ j
    fin_cases j
    · exact h0
    · exact hTail.mp h1
    · exact h2

/-- An initial one-step relative branch agrees with the smaller
three-frame relative fibre used in subsequent specializations. -/
def initialRelativePieriBranchFiberEquiv
    (L : Fin 4 → Finset (Fin n)) (x : Frames 3 n) (hF : (parameterFrameMatrix x 1).det ≠ 0)
    (a b : Fin p → Fin n) (hb : StrictAnti b) (k : Fin p) (O : Finset (Fin n))
    (hStep : ∀ i, (b i).val = pieriIncrement (fun i ↦ (a i).val) k i)
    (hInter : PieriInterlacing (fun i ↦ (a i).val) (fun i ↦ (b i).val))
    (hFirst : FirstPieriChange (fun i ↦ (a i).val) (fun i ↦ (b i).val) k) :
    InitialPieriBranchFiber L x a O k ≃
      schubertPieriRelativeFiber (initialPieriSuccessorPositions L b) a b k O x := by
  let K := initialPieriSuccessorPositions L b
  let e := headFlagIncidenceFiberEquiv K p x
  let X := InitialPieriBranchFiber L x a O k
  let Y := schubertPieriRelativeFiber K a b k O x
  have hWord : (fun i ↦ (b i).val) = pieriIncrement (fun i ↦ (a i).val) k := funext hStep
  have hK : (b k).val = (a k).val+1 := (hStep k).trans (by rw [pieriIncrement,ite_eq_left rfl])
  have hSplit (w : X) : (∀ j l, l ≤ n → (K j ∩ spectralPrefix n l).card ≤
      Module.finrank ℂ ↥(w.val ⊓ (coordinateHead n l).comap (parameterFrameMatrix x j).mulVecLin)) ∧
      lineIn a O x (b k).val w.val := by
    obtain ⟨_,_,hq,hr⟩ := w.property.2.2.2
    refine ⟨(initialPieriHeads_iff L b hb x hF _).mpr ⟨w.property.2.1,w.property.2.2.1,fun i ↦ ?_⟩,?_⟩
    · rw [hStep i]
      exact hq i
    · rw [show (b k).val = (a k).val+1 from hK]
      exact hr
  let f (w : Y) : X := by
    let u := e ⟨w.val,w.property.1⟩
    obtain ⟨h0,h3,hB⟩ := (initialPieriHeads_iff L b hb x hF u.val).mp u.property.2
    refine ⟨u.val,u.property.1,h0,h3,hWord ▸ hInter,hWord ▸ hFirst,fun i ↦ ?_,?_⟩
    · rw [← hStep i]
      exact hB i
    · rw [← hK]
      exact w.property.2
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro W V h
    have hv := congrArg (fun z : X ↦ z.val) h
    let w : {w : GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p // (w,x) ∈ headFlagIncidenceSet K p} :=
      ⟨W.val,W.property.1⟩
    let v : {w : GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p // (w,x) ∈ headFlagIncidenceSet K p} :=
      ⟨V.val,V.property.1⟩
    change (e w).val = (e v).val at hv
    have he : w = v := e.injective (Subtype.ext hv)
    exact Subtype.ext (congrArg (fun z : {w : GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p //
      (w,x) ∈ headFlagIncidenceSet K p} ↦ z.val) he)
  · intro w
    let u : HeadFlagIncidenceFiber K p x := ⟨w.val,w.property.1,(hSplit w).1⟩
    let z := e.symm u
    have he : e z = u := e.apply_symm_apply _
    have hv : grassmannianCoordinatePlane z.val = w.val := congrArg Subtype.val he
    let q : Y := ⟨z.val,z.property,hv.symm ▸ (hSplit w).2⟩
    exact ⟨q,Subtype.ext hv⟩

/-- The hard first branch agrees with the ordinary three-frame
incidence of its hard shifted flag word. -/
def initialHardPieriBranchFiberEquiv
    (L : Fin 4 → Finset (Fin n)) (x : Frames 3 n) (hF : (parameterFrameMatrix x 1).det ≠ 0)
    (a b : Fin p → Fin n) (ha : StrictAnti a) (hb : StrictAnti b)
    (k : Fin p) (hk : k.val = 0) (O : Finset (Fin n))
    (hOther : ∀ i ≠ k, b i = a i) (hShift : (a k).val+1 ≤ (b k).val)
    (hTail : pieriTail ℂ n ((a k).val+1) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ =
      pieriTail ℂ n (b k).val) :
    InitialPieriBranchFiber L x a O k ≃
      HeadFlagIncidenceFiber (initialPieriSuccessorPositions L b) p x := by
  apply Equiv.subtypeEquivRight
  intro W
  have hSelf : PieriInterlacing (fun i ↦ (a i).val) (fun i ↦ (a i).val) :=
    ⟨fun _ ↦ le_rfl,fun _ _ h ↦ ha h⟩
  have hFirst : FirstPieriChange (fun i ↦ (a i).val) (pieriIncrement (fun i ↦ (a i).val) k) k :=
    firstPieriChange_increment hSelf (fun _ _ ↦ rfl)
  have hInter : PieriInterlacing (fun i ↦ (a i).val) (pieriIncrement (fun i ↦ (a i).val) k) :=
    (pieriInterlacing_increment_iff hSelf k).mpr (fun i hi ↦ by omega)
  have hWord (i : Fin p) : (if i = k then (b k).val else (a i).val) = (b i).val := by
    by_cases hi : i = k
    · subst i
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hi,hOther i hi]
  have hBranch := pieri_initial_firstBranch_iff_hardShift (pieriTail ℂ n) (pieriTail_antitone ℂ n)
    (fun i ↦ (a i).val) k hk (b k).val hShift (InitialRead x W)
    (flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ) hTail
  have hBranch' : InitialPieriBranchAt a O (InitialRead x W) k ↔
      ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(InitialRead x W ⊓ pieriTail ℂ n (b i).val) := by
    unfold InitialPieriBranchAt
    dsimp only
    simp only [hInter,hFirst,true_and]
    refine hBranch.trans (forall_congr' fun i ↦ ?_)
    rw [hWord i]
  change (_ ∧ _ ∧ _ ∧ InitialPieriBranchAt a O (InitialRead x W) k) ↔ _
  rw [initialPieriHeads_iff L b hb x hF W,hBranch']

end QtSelection.LR.Horn
