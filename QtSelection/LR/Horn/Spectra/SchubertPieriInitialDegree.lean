import QtSelection.LR.Horn.Spectra.SchubertPieriInitialBranchComparison
import QtSelection.LR.Horn.Spectra.SchubertPieriStageSuccessorRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstDegree

/-!
# Frame dimensions at the initial Pieri stage

Dropping the row condition adds its size to the ordinary frame
dimension. The relative one-step successor consumes one of those
parameters. The hard first successor consumes the entire row size.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

/-- Every retained triple has rank (p) at each frame. -/
theorem card_initialPieriSuccessorPositions
    (L : Fin 4 → Finset (Fin n)) (hL : ∀ i, (L i).card = p)
    (a : Fin p → Fin n) (ha : StrictAnti a) (i : Fin 3) :
    (initialPieriSuccessorPositions L a i).card = p := by
  fin_cases i
  · exact hL 0
  · exact card_pieriWordHeadPositions a ha
  · exact hL 3

private theorem initialPieriSuccessorPositions_replace_middle
    (L : Fin 4 → Finset (Fin n)) (a b : Fin p → Fin n) :
    pieriStageChildPositions (initialPieriSuccessorPositions L a) b = initialPieriSuccessorPositions L b := by
  funext i
  fin_cases i <;> simp [pieriStageChildPositions,initialPieriSuccessorPositions, Function.update]

/-- The initial three retained frame coordinates have relative
dimension equal to the degree of the omitted row. -/
theorem card_schubertFrameVariable_initialPieri_parent
    (hp : p ≤ n) (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDegree : C.val.card = A.val.card + B.val.card + R.val.card)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B)) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (initialPieriSuccessorPositions L a)) =
      Fintype.card (Fin 3 × Fin n × Fin n) + d := by
  dsimp only
  let L := schubertQuadrupleHeadIndices hp A B R C
  let K := initialPieriSuccessorPositions L a
  have hCard := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) a ha
  have hA : (pi (K 0)).card = (schubertLabelDual hp A).val.card :=
    congrArg YoungDiagram.card (pi_schubertLabelSlots hp (schubertLabelDual hp A))
  have hB : (pi (K 1)).card = (schubertLabelDual hp B).val.card := by
    change (pi (pieriWordHeadPositions a)).card = _
    rw [hSlots,pi_schubertLabelSlots]
  have hC : (pi (K 2)).card = C.val.card := congrArg YoungDiagram.card (pi_schubertLabelSlots hp C)
  have hCA := card_schubertLabel_add_dual hp A
  have hCB := card_schubertLabel_add_dual hp B
  have hD : C.val.card = A.val.card + B.val.card + d := by
    simpa only [hR,rowShape_card] using hDegree
  have hSub := Nat.add_sub_of_le (Nat.mul_le_mul hp (Nat.sub_le n p) :
    p*(n-p) ≤ n*n)
  change Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) = _
  simp only [card_schubertFrameVariable,card_terminalSchubertReference hp,card_pi_terminalSchubertReference hp,
    Finset.card_compl,Fintype.card_prod,Fintype.card_fin,Fin.sum_univ_three]
  change p*(n-p) + (((pi (K 0)).card + (n*n-(n-(K 0).card)*p)) +
    ((pi (K 1)).card + (n*n-(n-(K 1).card)*p)) +
    ((pi (K 2)).card + (n*n-(n-(K 2).card)*p))) = _
  rw [hCard 0,hCard 1,hCard 2,hA,hB,hC,mul_comm (n-p) p]
  omega

/-- A one-step initial successor has ordinary frame dimension plus the
number of its additional omitted row equations. -/
theorem card_schubertFrameVariable_initialPieri_successor
    (hp : p ≤ n) (hd : 0 < d) (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDegree : C.val.card = A.val.card + B.val.card + R.val.card)
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B)) (j : Fin p)
    (hStep : Fin.val ∘ b = pieriIncrement (Fin.val ∘ a) j)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (initialPieriSuccessorPositions L b)) =
      Fintype.card (Fin 3 × Fin n × Fin n) + (d-1) := by
  dsimp only
  let L := schubertQuadrupleHeadIndices hp A B R C
  let K := initialPieriSuccessorPositions L a
  let s : PieriStageSuccessor a a j := ⟨(b,j),le_rfl,hStep,hInter,hFirst⟩
  have hCard := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) a ha
  have hDim := card_schubertFrameVariable_initialPieri_parent hp A B R C hR hDegree a ha hSlots
  have h := card_schubertFrameVariable_pieriStageChild_add_one K hCard a a ha rfl j s hp
  change Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (pieriStageChildPositions K b)) + 1 =
    Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) at h
  rw [initialPieriSuccessorPositions_replace_middle] at h
  dsimp only at hDim
  change Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) = _ at hDim
  rw [hDim] at h
  change Fintype.card (SchubertFrameVariable (terminalSchubertReference n p)
    (initialPieriSuccessorPositions L b)) = Fintype.card (Fin 3 × Fin n × Fin n) + (d-1)
  apply Nat.add_right_cancel (m := 1)
  rw [Nat.add_assoc, Nat.sub_add_cancel hd]
  exact h

/-- The hard first initial successor is a top-degree three-frame
condition. -/
theorem initialPieriHardSuccessor_topDegree
    (hp : p ≤ n) (hd : 0 < d) (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDegree : C.val.card = A.val.card + B.val.card + R.val.card)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (z : Fin p) (hz : z.val = 0) (hFit : (a z).val+(d-1)+1 < n) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    let K := initialPieriSuccessorPositions L (pieriHardFirstWord a z (d-1) hFit)
    p*(n-p) + ∑ i, (pi (K i)).card = Fintype.card (Fin 3) * (p*(n-p)) := by
  dsimp only
  let L := schubertQuadrupleHeadIndices hp A B R C
  let K := initialPieriSuccessorPositions L a
  have hCard := card_initialPieriSuccessorPositions L (card_schubertQuadrupleHeadIndices hp A B R C) a ha
  have hDim := card_schubertFrameVariable_initialPieri_parent hp A B R C hR hDegree a ha hSlots
  have hc : d-1+1 = d := Nat.sub_add_cancel hd
  have hD : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
      Fintype.card (Fin 3 × Fin n × Fin n) + (d-1+1) := by
    rw [hc]
    exact hDim
  have h := pieriHardFirstWord_topDegree K hCard hp a ha rfl z hz (d-1) hFit hD
  dsimp only at h
  change p*(n-p) + ∑ i, (pi (pieriStageChildPositions K (pieriHardFirstWord a z (d-1) hFit) i)).card = _ at h
  rwa [initialPieriSuccessorPositions_replace_middle] at h

end QtSelection.LR.Horn
