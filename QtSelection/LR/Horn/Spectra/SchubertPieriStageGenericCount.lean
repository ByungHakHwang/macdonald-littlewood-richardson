import QtSelection.LR.Horn.Spectra.SchubertPieriStageSuccessorRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriStageBranchCount

/-!
# Generic one-step count for relative Pieri successors

The common open of exact regular children gives disjoint central fibres.
Their sum is the finite nearby count on the full moving frame base.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

variable {n p : ℕ}

noncomputable instance fintype_pieriStageSuccessor (a b : Fin p → Fin n) (j : Fin p) :
    Fintype (PieriStageSuccessor a b j) := Fintype.ofFinite _

private theorem pieriStageSuccessor_eq_of_childPositions_eq
    (L : Fin 3 → Finset (Fin n)) (a b : Fin p → Fin n) (j : Fin p)
    {s t : PieriStageSuccessor a b j}
    (h : pieriStageChildPositions L s.val.1 = pieriStageChildPositions L t.val.1) : s = t := by
  have hWord := congrFun h 1
  rw [pieriStageChildPositions_middle, pieriStageChildPositions_middle] at hWord
  have hs : StrictAnti s.val.1 := fun _ _ h ↦ s.property.2.2.1.strictAnti h
  have ht : StrictAnti t.val.1 := fun _ _ h ↦ t.property.2.2.1.strictAnti h
  have hc := pieriWord_eq_of_headPositions_eq s.val.1 t.val.1 hs ht hWord
  have ht' : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ s.val.1) t.val.2 := hc.symm ▸ t.property.2.2.2
  exact Subtype.ext (Prod.ext hc (s.property.2.2.2.index_eq ht'))

/-- One principal open supplies the one-step Pieri count wherever the
omitted-row order makes every successor a relative branch. -/
theorem exists_principal_open_pieriStage_relative_count
    (L : Fin 3 → Finset (Fin n)) (hL : ∀ i, (L i).card = p)
    (a b : Fin p → Fin n) (ha : StrictAnti a)
    (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b)) (hWord : L 1 = pieriWordHeadPositions b)
    (j : Fin p) (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (l : ℕ) (hSurvive : b j ∈ ((Finset.univ.image a) ∪ O)ᶜ)
    (hi : pieriCoordinateCut ((Finset.univ.image a) ∪ O)ᶜ (b j).val < l)
    (hl : l ≤ (((Finset.univ.image a) ∪ O)ᶜ).card) (hp : p ≤ n)
    (hDisjoint : Disjoint (Finset.univ.image a) O)
    (hAbove : ∀ (s : PieriStageSuccessor a b j) (i : Fin p) (r : Fin n),
      s.val.1 i ≤ r → r ∉ (Finset.univ.image a) ∪ O → ∀ o ∈ O, s.val.1 i < o)
    (hDim : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) L) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card + 1) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : Frames n, MvPolynomial.eval y f ≠ 0 →
        (∀ i, (parameterFrameMatrix y i).det ≠ 0) ∧
        (∀ s : PieriStageSuccessor a b j,
          Finite (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O y)) ∧
        ∀ᶠ z in 𝓝 (y,0),
          Finite (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) z) ∧
          Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) z) =
            ∑ s : PieriStageSuccessor a b j,
              Nat.card (schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O y) := by
  classical
  let β := PieriStageSuccessor a b j
  let K (s : β) := pieriStageChildPositions L s.val.1
  have hK (s : β) := card_pieriStageChildPositions L hL s.val.1 (fun _ _ h ↦ s.property.2.2.1.strictAnti h)
  have hb : StrictAnti b := fun _ _ h ↦ hInter.strictAnti h
  have hSize (s : β) : Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) (K s)) =
      Fintype.card (Fin 3 × Fin n × Fin n) + O.card := by
    have h := card_schubertFrameVariable_pieriStageChild_add_one L hL a b hb hWord j s hp
    rw [hDim] at h
    exact Nat.add_right_cancel h
  obtain ⟨f,hf,hF⟩ := exists_principal_open_pieriRelativeFamilyRegularity hp a ha K hK
    (fun s ↦ s.val.1) (fun s ↦ s.val.2) (fun _ ↦ O) (fun s ↦ pieriStageChildPositions_middle L s.val.1)
    (fun s ↦ s.property.2.2.1) (fun s ↦ s.property.2.2.2) (fun _ ↦ hDisjoint) hAbove hSize
  let h := ∏ i : Fin 3, frameDetPolynomial (n := n) i
  have hH : h ≠ 0 := by
    let yId : Frames n := fun u ↦ (1 : Matrix (Fin n) (Fin n) ℂ) u.2.1 u.2.2
    have hId (i : Fin 3) : parameterFrameMatrix yId i = 1 := rfl
    have he : MvPolynomial.eval yId h = 1 := by simp only [h,map_prod,eval_frameDetPolynomial,hId,Matrix.det_one,Finset.prod_const_one]
    exact fun hz ↦ zero_ne_one (hz ▸ he)
  refine ⟨h*f,mul_ne_zero hH hf,fun y hy ↦ ?_⟩
  rw [map_mul] at hy
  have hDet (i : Fin 3) : (parameterFrameMatrix y i).det ≠ 0 := by
    have hh := (mul_ne_zero_iff.mp hy).1
    simp only [h,map_prod,eval_frameDetPolynomial] at hh
    exact Finset.prod_ne_zero_iff.mp hh i (Finset.mem_univ i)
  have hOpen (s : β) := hF y (mul_ne_zero_iff.mp hy).2 s
  let B (s : β) := schubertPieriRelativeFiber (K s) a s.val.1 s.val.2 O y
  have hCover := mem_schubertPieriStageFiber_zero_iff_exists_successor L a b hInter hWord j hFirst O l hSurvive hi hl y (hDet 1)
  have hDisj : Pairwise fun s t ↦ Disjoint (B s) (B t) := by
    intro s t hNe
    apply Set.disjoint_left.mpr
    intro w hw ht
    have hs := ((hOpen s).2.1 w hw.1 hw.2).2
    have ht' := ((hOpen t).2.1 w ht.1 ht.2).2
    exact hNe (pieriStageSuccessor_eq_of_childPositions_eq L a b j (funext fun i ↦ (hs i).symm.trans (ht' i)))
  refine ⟨hDet,eventually_card_schubertPieriStageFiber_eq_sum_of_localBranches L a b j O l y hDet B hDisj hCover ?_⟩
  intro w hw
  have hW : (w.val.1,(y,0)) ∈ schubertPieriStageIncidenceSet L p a b j O l := hw ▸ w.property
  obtain ⟨s,hs⟩ := (hCover w.val.1).mp hW
  have hy' : w.val.2.1 = y := congrArg Prod.fst hw
  have hz' : w.val.2.2 = 0 := congrArg Prod.snd hw
  have hC : w.val.1 ∈ schubertPieriRelativeFiber (K s) a s.val.1 s.val.2 O w.val.2.1 := hy'.symm ▸ hs
  obtain ⟨hAt,hEx⟩ := (hOpen s).2.1 w.val.1 hs.1 hs.2
  have hInv : ∀ i, (parameterFrameMatrix w.val.2.1 i).det ≠ 0 := hy'.symm ▸ hDet
  exact exists_openPartialHomeomorph_at_pieriStageSuccessor L hL a b ha hInter hWord j hFirst O l
    hSurvive hi hl hp w hz' hInv s hC hAt (hy'.symm ▸ hEx) (hy'.symm ▸ (hOpen s).2.2)

end QtSelection.LR.Horn
