import QtSelection.LR.Horn.Spectra.SchubertPieriInitialBranchPointsData
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialSuccessorPoints
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialExactSeparation
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialCountRegularity
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialWindow

/-!
# The generic initial four-frame count

The canonical omitted window and one fixed row permutation produce a
four-frame fibre. On one principal open of retained frames all its
relative and hard branches are exact and regular, so the actual
four-frame intersection number is the sum of their counts.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ
private abbrev InitialRead (x : Frames 3 n) (W : Submodule ℂ (Fin n → ℂ)) :=
  (W.map (parameterFrameMatrix x 1).mulVecLin).map (pieriReverseRead n)

/-- The initial Pieri decomposition computes the actual four-frame
count on a common retained-frame principal open. -/
theorem exists_principal_open_initialPieriCount
    (hp : p ≤ n) (hd : 0 < d) (hdN : d ≤ n-p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDeg : C.val.card = A.val.card + B.val.card + R.val.card)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (z : Fin p) (hz : z.val = 0) :
    let L := schubertQuadrupleHeadIndices hp A B R C
    let O := pieriStageOmissions a ha z (d-1) ((Nat.sub_le _ _).trans hdN)
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      (∀ j, (parameterFrameMatrix x j).det ≠ 0) ∧
      headFlagIntersectionNumber L (card_schubertQuadrupleHeadIndices hp A B R C) hp
        (schubertQuadrupleHeadIndices_degree_bound hp A B R C hDeg) =
        ∑ k : Fin p, Nat.card (InitialPieriBranchFiber L x a O k) := by
  classical
  dsimp only
  let L := schubertQuadrupleHeadIndices hp A B R C
  let S := terminalSchubertReference n p
  let hQ := (Nat.sub_le d 1).trans hdN
  let O := pieriStageOmissions a ha z (d-1) hQ
  have hO : Disjoint (Finset.univ.image a) O := disjoint_pieriStageOmissions a ha z (d-1) hQ
  have hCard : O.card = d-1 := card_pieriStageOmissions a ha z (d-1) hQ
  have hQ' : d-1 ≤ ((Finset.univ.image a)ᶜ).card := by
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ ha.injective,
      Finset.card_univ,Fintype.card_fin]
    exact hQ
  obtain ⟨σ,hσ,hFrame⟩ := exists_initialPieriPermutedFrame hp hd hdN a ha O hO hCard
  obtain ⟨f,hf,hRel⟩ := exists_principal_open_initialPieriRelativeRegularity hp hd hdN A B R C hR hDeg a ha hSlots z hz
  let HardGood (x : Frames 3 n) := ∀ hFit : (a z).val+(d-1)+1 < n,
    let b := pieriHardFirstWord a z (d-1) hFit
    let K := initialPieriSuccessorPositions L b
    (∀ w : HeadFlagIncidenceFiber K p x,
      flagPosition w.val (coordinateHead n) = S ∧
      ∀ i, flagPosition (w.val.map (parameterFrameMatrix x i).mulVecLin) (coordinateHead n) = K i) ∧
    (∀ u : SchubertFrameVariable S K → ℂ, schubertFrameProjection S K u = x →
      ∃ D : (SchubertFrameVariable S K → ℂ) ≃L[ℂ] Frames 3 n,
        HasStrictFDerivAt (schubertFrameProjection S K)
          (D : (SchubertFrameVariable S K → ℂ) →L[ℂ] Frames 3 n) u)
  have hHardOpen :
      ∃ g : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, g ≠ 0 ∧
        ∀ x, MvPolynomial.eval x g ≠ 0 → HardGood x := by
    by_cases hFit : (a z).val+(d-1)+1 < n
    · obtain ⟨g,hg,hG⟩ := exists_principal_open_initialPieriHardRegularity hp hd A B R C hR hDeg a ha hSlots z hz hFit
      exact ⟨g,hg,fun x hx _ ↦ (hG x hx).2⟩
    · exact ⟨1,one_ne_zero,fun _ _ h ↦ (hFit h).elim⟩
  obtain ⟨g,hg,hHard⟩ := hHardOpen
  let P := ∏ i : Fin 3, frameDetPolynomial (n := n) i
  have hP : P ≠ 0 := by
    let xId : Frames 3 n := fun u ↦ (1 : Matrix (Fin n) (Fin n) ℂ) u.2.1 u.2.2
    have hI (i : Fin 3) : parameterFrameMatrix xId i = 1 := rfl
    have hEval : MvPolynomial.eval xId P = 1 := by
      simp only [P,map_prod,eval_frameDetPolynomial,hI,Matrix.det_one,Finset.prod_const_one]
    exact fun hn ↦ zero_ne_one (hn ▸ hEval)
  refine ⟨(P*f)*g,mul_ne_zero (mul_ne_zero hP hf) hg,fun x hx ↦ ?_⟩
  simp only [map_mul,mul_ne_zero_iff] at hx
  have hInv (i : Fin 3) : (parameterFrameMatrix x i).det ≠ 0 := by
    have hxP := hx.1.1
    simp only [P,map_prod,eval_frameDetPolynomial] at hxP
    exact Finset.prod_ne_zero_iff.mp hxP i (Finset.mem_univ i)
  let G := σ.permMatrix ℂ * parameterFrameMatrix x 1
  obtain ⟨hG,hSpec⟩ := hFrame (parameterFrameMatrix x 1) (hInv 1)
  let y := insertThirdIncidenceFrame x G
  have hInvY (i : Fin 4) : (parameterFrameMatrix y i).det ≠ 0 := by
    fin_cases i
    · exact hInv 0
    · exact hInv 1
    · exact hG
    · exact hInv 2
  have hDrop : chevalleyDropRowFrame y = x := chevalleyDropRowFrame_insertThird x G
  have hPerm : parameterFrameMatrix y 2 = σ.permMatrix ℂ * parameterFrameMatrix y 1 := rfl
  let Inc := headFlagIncidenceSet L p
  have hBranch (j : Fin p) (U : InitialPieriBranchFiber L x a O j) :
      ∃ b : Fin p → Fin n, StrictAnti b ∧ (∀ i ≠ j, b i = a i) ∧
        flagPosition (U.val.map (parameterFrameMatrix x 1).mulVecLin) (coordinateHead n) = pieriWordHeadPositions b ∧
        (∀ w : Inc, grassmannianCoordinatePlane w.val.1 = U.val → w.val.2 = y →
          ∃ V : OpenPartialHomeomorph Inc (Frames 4 n),
            w ∈ V.source ∧ EqOn V (fun u : Inc ↦ u.val.2) V.source) := by
    by_cases hj : j = z
    · subst j
      by_cases hFit : (a z).val+(d-1)+1 < n
      · let b := pieriHardFirstWord a z (d-1) hFit
        have hb : StrictAnti b := strictAnti_pieriHardFirstWord a z hz (d-1) hFit ha
        have hShift : (b z).val = (a z).val+(d-1)+1 := pieriHardFirstWord_self a z (d-1) hFit
        have hFit' : d-1 ≤ n-1-(a z).val := by omega
        have hTail : pieriTail ℂ n ((a z).val+1) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ =
            pieriTail ℂ n (b z).val := by
          rw [hShift]
          exact pieriTail_inf_initialOmittedWindow_eq_tail a ha z hz (d-1) hQ' hFit'
        have hOther (i : Fin p) (hi : i ≠ z) : b i = a i := pieriHardFirstWord_of_ne a (d-1) hFit hi
        let e := initialHardPieriBranchFiberEquiv L x (hInv 1) a b ha hb z hz O hOther (by rw [hShift]; omega) hTail
        let V := e U
        have hV : V.val = U.val := rfl
        obtain ⟨hPos,hReg⟩ := hHard x hx.2 hFit
        obtain ⟨hAt,hEx⟩ := hPos V
        have hO' (i : Fin n) : i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val+(d-1) := by
          rw [← hCard]
          exact mem_pieriOmittedRows_pivotComplement_iff_of_fit a ha z hz (d-1) hQ' hFit' i
        refine ⟨b,hb,hOther,?_,?_⟩
        · rw [← hV]
          exact hEx 1
        · intro w hw hy
          apply exists_openPartialHomeomorph_at_initialHardSuccessor hp (Nat.zero_lt_of_lt z.isLt) hd A B R C hR
            a ha hSlots z hz hFit O hO' σ hσ w (hy.symm ▸ hInvY) (hy.symm ▸ hPerm)
          · rw [hw,← hV]
            exact hAt
          · intro i
            rw [hw,hy,hDrop,← hV]
            exact hEx i
          · intro u hu
            rw [hy,hDrop] at hu
            exact hReg u hu
      · have hSat : n-1-(a z).val ≤ d-1 := by omega
        have hEmpty : IsEmpty (InitialPieriBranchFiber L x a O z) :=
          isEmpty_initialPieriBranchFiber_of_saturatedWindow L x a ha z hz (d-1) hQ' hSat
        exact (hEmpty.false U).elim
    · obtain ⟨s,hs⟩ := exists_initialPieriRelativeSuccessor_of_branch a O z j hz hj (InitialRead x U.val)
        U.property.2.2.2
      subst j
      let b := s.val.val.1
      let k := s.val.val.2
      have hStep : Fin.val ∘ b = pieriIncrement (Fin.val ∘ a) k := s.val.property.2.1
      have hI : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b) := s.val.property.2.2.1
      have hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) k := s.val.property.2.2.2
      have hb : StrictAnti b := fun _ _ h ↦ hI.strictAnti h
      have hVals (i : Fin p) : (b i).val = pieriIncrement (fun j ↦ (a j).val) k i := congrFun hStep i
      have hOther (i : Fin p) (hi : i ≠ k) : b i = a i := Fin.ext (by rw [hVals i,pieriIncrement,ite_eq_right hi,Nat.add_zero])
      let V := initialRelativePieriBranchFiberEquiv L x (hInv 1) a b hb k O hVals hI hFirst U
      have hV : grassmannianCoordinatePlane V.val = U.val :=
        initialRelativePieriBranchFiberEquiv_plane L x (hInv 1) a b hb k O hVals hI hFirst U
      obtain ⟨_,hPos,hReg⟩ := hRel x hx.1.2 s
      obtain ⟨hAt,hEx⟩ := hPos V
      refine ⟨b,hb,hOther,?_,?_⟩
      · rw [← hV]
        exact hEx 1
      · intro w hw hy
        apply exists_openPartialHomeomorph_at_initialRelativeSuccessor hp (Nat.zero_lt_of_lt z.isLt) hd
          A B R C hR a b ha hSlots k hStep hI hFirst O hO hCard σ hσ w (hy.symm ▸ hInvY) (hy.symm ▸ hPerm)
        · rw [hw,← hV]
          exact hAt
        · intro i
          rw [hw,hy,hDrop,← hV]
          exact hEx i
        · rw [hw,hy,parameterFrameMatrix_insertThird_one,← hV]
          exact V.property.2
        · intro u hu
          rw [hy,hDrop] at hu
          exact hReg u hu
  have hSep : InitialPieriBranchesSeparate L x a O := by
    apply initialPieriBranchesSeparate_of_exactPositions L x a O
    intro j U
    obtain ⟨b,hb,hUn,hEx,_⟩ := hBranch j U
    exact ⟨b,hb,hUn,hEx⟩
  have hLocal (w : Inc) (hw : w.val.2 = y) :
      ∃ V : OpenPartialHomeomorph Inc (Frames 4 n),
        w ∈ V.source ∧ EqOn V (fun u : Inc ↦ u.val.2) V.source := by
    let W := grassmannianCoordinatePlane w.val.1
    have hW : Module.finrank ℂ W = p :=
      ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).finrank_map_eq w.val.1.val).trans w.val.1.property
    have hHead := w.property
    change (w.val.1,w.val.2) ∈ headFlagIncidenceSet L p at hHead
    rw [hw] at hHead
    obtain ⟨h0,h3,j,hj⟩ := (quadrupleIncidence_iff_initialPieriBranches hp (Nat.zero_lt_of_lt z.isLt)
      A B R C hR x G hG (hInv 1) a ha hSlots O hSpec W hW).mp hHead
    let U : InitialPieriBranchFiber L x a O j := ⟨W,hW,h0,h3,hj⟩
    obtain ⟨_,_,_,_,hInvChart⟩ := hBranch j U
    exact hInvChart w rfl hw
  exact ⟨hInv,headFlagIntersectionNumber_eq_sum_initialPieriBranches_of_local hp (Nat.zero_lt_of_lt z.isLt)
    A B R C hR hDeg x G hG (hInv 1) a ha hSlots O hSpec hSep hLocal⟩

end QtSelection.LR.Horn
