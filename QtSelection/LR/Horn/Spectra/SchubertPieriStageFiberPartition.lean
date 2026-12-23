import QtSelection.LR.Horn.Spectra.SchubertPieriStageSupport
import QtSelection.LR.Horn.Spectra.SchubertPieriStageIncidenceTopology
import QtSelection.LR.Horn.Spectra.SchubertPieriTailHead

/-!
# Geometric fibres of the one-step Pieri successors

At zero the full normalized pencil is exactly the union of the retained
relative incidences of the bounded successor words. The three weak frame
conditions are those of the actual Grassmannian chart.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

variable {n p : ℕ}

/-- A bounded successor at or before the parent's first changed pivot. -/
abbrev PieriStageSuccessor (a b : Fin p → Fin n) (j : Fin p) :=
  {ck : (Fin p → Fin n) × Fin p // ck.2 ≤ j ∧
    Fin.val ∘ ck.1 = pieriIncrement (Fin.val ∘ b) ck.2 ∧
    PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ ck.1) ∧
    FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ ck.1) ck.2}

/-- Only the middle head position changes in a relative successor. -/
def pieriStageChildPositions (L : Fin 3 → Finset (Fin n)) (c : Fin p → Fin n) :
    Fin 3 → Finset (Fin n) := Function.update L 1 (pieriWordHeadPositions c)

@[simp] theorem pieriStageChildPositions_middle (L : Fin 3 → Finset (Fin n)) (c : Fin p → Fin n) :
    pieriStageChildPositions L c 1 = pieriWordHeadPositions c := by simp [pieriStageChildPositions]

/-- The relative incidence at a fixed ordered triple of retained frames. -/
def schubertPieriRelativeFiber (K : Fin 3 → Finset (Fin n)) (a c : Fin p → Fin n) (k : Fin p)
    (O : Finset (Fin n)) (y : Frames n) : Set (Gr n p) :=
  {w | (w,y) ∈ headFlagIncidenceSet K p ∧
    ((((grassmannianCoordinatePlane w).map (parameterFrameMatrix y 1).mulVecLin).map
        (pieriReverseRead n) ⊓ pieriTail ℂ n (c k).val) ⊓
      flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≠ ⊥)}

private theorem pieriTail_eq_bot_of_ge {u : ℕ} (h : n ≤ u) : pieriTail ℂ n u = ⊥ := by
  ext v
  rw [mem_pieriTail,Submodule.mem_bot]
  constructor
  · intro hv
    funext r
    exact hv r (r.isLt.trans_le h)
  · rintro rfl r _
    rfl

private theorem tailBounds_lt_of_pieriIncrement (b : Fin p → Fin n) (k : Fin p)
    (W : Submodule ℂ (Fin n → ℂ))
    (h : ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) k i))) :
    ∀ i, pieriIncrement (Fin.val ∘ b) k i < n := by
  intro i
  by_contra! hi
  have hRank := h i
  rw [pieriTail_eq_bot_of_ge hi, inf_bot_eq,finrank_bot] at hRank
  omega

/-- The central normalized incidence is exactly covered by its bounded
relative children, including the cases in which some children are empty. -/
theorem mem_schubertPieriStageFiber_zero_iff_exists_successor
    (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hWord : L 1 = pieriWordHeadPositions b)
    (j : Fin p) (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (l : ℕ) (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hi : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card)
    (y : Frames n) (hF : (parameterFrameMatrix y 1).det ≠ 0) (w : Gr n p) :
    (w,(y,0)) ∈ schubertPieriStageIncidenceSet L p a b j O l ↔
      ∃ t : PieriStageSuccessor a b j,
        w ∈ schubertPieriRelativeFiber (pieriStageChildPositions L t.val.1) a t.val.1 t.val.2 O y := by
  let W := grassmannianCoordinatePlane w
  let V := (W.map (parameterFrameMatrix y 1).mulVecLin).map (pieriReverseRead n)
  let M := flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ
  let Outer := ∀ i : Fin 3, i ≠ 1 → ∀ k ≤ n, (L i ∩ spectralPrefix n k).card ≤
    Module.finrank ℂ ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix y i).mulVecLin)
  have hWeak (c : Fin p → Fin n) (hc : StrictAnti c) (K : Fin 3 → Finset (Fin n))
      (hK : K 1 = pieriWordHeadPositions c) (hOuter : ∀ i, i ≠ 1 → K i = L i) :
      (w,y) ∈ headFlagIncidenceSet K p ↔ Outer ∧ ∀ i : Fin p,
        i.val+1 ≤ Module.finrank ℂ ↥(V ⊓ pieriTail ℂ n (c i).val) := by
    have hMiddle := pieriTailBounds_iff_headFrameBounds c hc W (parameterFrameMatrix y 1) hF
    constructor
    · intro h
      exact ⟨fun i hi k hk ↦ hOuter i hi ▸ h i k hk,
        hMiddle.mpr (fun k hk ↦ hK ▸ h 1 k hk)⟩
    · rintro ⟨ho,hm⟩ i k hk
      by_cases hi : i = 1
      · subst i
        rw [hK]
        exact hMiddle.mp hm k hk
      · rw [hOuter i hi]
        exact ho i hi k hk
  have hb : StrictAnti b := fun _ _ h ↦ hInter.strictAnti h
  constructor
  · rintro ⟨hInc,hRow⟩
    have hWhole : V ⊓ (pieriTail ℂ n ((b j).val+1) ⊓ M) ≠ ⊥ := by
      change V ⊓ coordinatePieriSection ((Finset.univ.image a) ∪ O)ᶜ
        (pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val) l 0 ≠ ⊥ at hRow
      rw [coordinatePieriSection_zero_of_mem _ hSurvive hi hl,inf_comm (flagCoordinateSubspace _)] at hRow
      exact hRow
    obtain ⟨ho,hm⟩ := (hWeak b hb L hWord (fun _ _ ↦ rfl)).mp hInc
    obtain ⟨k,hk,hI,hFirst',hRank,hMeet⟩ :=
      (pieri_coordinate_stage_specialization_iff_successors a b hInter j hFirst O V).mp ⟨hm,hWhole⟩
    let c (i : Fin p) : Fin n := ⟨_,tailBounds_lt_of_pieriIncrement b k V hRank i⟩
    have hc : StrictAnti c := fun _ _ hij ↦ hI.strictAnti hij
    let t : PieriStageSuccessor a b j := ⟨(c,k),hk,rfl,hI,hFirst'⟩
    refine ⟨t,(hWeak c hc (pieriStageChildPositions L c) (pieriStageChildPositions_middle L c)
      (fun i hi ↦ Function.update_of_ne hi _ _)).mpr ⟨ho,hRank⟩,hMeet⟩
  · rintro ⟨t,hInc,hMeet⟩
    let c := t.val.1
    let k := t.val.2
    rcases t.property with ⟨hk,hStep,hI,hs⟩
    change Fin.val ∘ c = _ at hStep
    have hc : StrictAnti c := fun _ _ hij ↦ hI.strictAnti hij
    obtain ⟨ho,hm⟩ := (hWeak c hc (pieriStageChildPositions L c) (pieriStageChildPositions_middle L c)
      (fun i hi ↦ Function.update_of_ne hi _ _)).mp hInc
    have hRank : ∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(V ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) k i)) :=
      fun i ↦ congrFun hStep i ▸ hm i
    have hRow : (V ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) k k)) ⊓ M ≠ ⊥ :=
      congrFun hStep k ▸ hMeet
    have hInter' : PieriInterlacing (Fin.val ∘ a) (pieriIncrement (Fin.val ∘ b) k) := hStep ▸ hI
    have hFirst' : FirstPieriChange (Fin.val ∘ a) (pieriIncrement (Fin.val ∘ b) k) k := hStep ▸ hs
    obtain ⟨hParent,hWhole⟩ := (pieri_coordinate_stage_specialization_iff_successors a b hInter j hFirst O V).mpr
      ⟨k,hk,hInter',hFirst',hRank,hRow⟩
    refine ⟨(hWeak b hb L hWord (fun _ _ ↦ rfl)).mpr ⟨ho,hParent⟩,?_⟩
    change V ⊓ coordinatePieriSection ((Finset.univ.image a) ∪ O)ᶜ
      (pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val) l 0 ≠ ⊥
    rw [coordinatePieriSection_zero_of_mem _ hSurvive hi hl,inf_comm (flagCoordinateSubspace _)]
    exact hWhole

/-- A strict decreasing word is recovered from its reversed head position. -/
theorem pieriWord_eq_of_headPositions_eq (b c : Fin p → Fin n) (hb : StrictAnti b) (hc : StrictAnti c)
    (h : pieriWordHeadPositions b = pieriWordHeadPositions c) : b = c := by
  let S := pieriWordHeadPositions b
  let hS := card_pieriWordHeadPositions b hb
  have hb' := orderEmbOfFin_pieriWordHeadPositions b hb hS
  have hc' : S.orderEmbOfFin hS = fun i ↦ (c i).rev := by
    symm
    apply Finset.orderEmbOfFin_unique hS
    · intro i
      rw [h]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · intro i j hij
      exact Fin.rev_lt_rev.mpr (hc hij)
  exact funext fun i ↦ Fin.rev_injective (congrFun (hb'.symm.trans hc') i)

end QtSelection.LR.Horn
