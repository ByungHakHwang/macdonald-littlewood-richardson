import QtSelection.LR.Horn.Spectra.SchubertPieriLayerFiber
import QtSelection.LR.Horn.Spectra.SchubertPieriHardRelativeEquality
import QtSelection.LR.Horn.Spectra.SchubertPieriHardStageRegularity

/-!
# Identifying the central relative successors with stationary fibres

The ordinary first successor is the completed hard word when its cut
fits. Its relative section and its hard fibre both vanish at saturation.
Every later successor is already the stationary relative condition.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d t : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ

/-- Every central successor is the actual stationary fibre of the
corresponding bounded word at the next layer. -/
theorem schubertPieriLayerFiber_successor_eq_relative
    (hp₀ : 0 < p) (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hd : d ≤ n-p) (ht : t < d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t) (j : Fin p)
    (hFirst : FirstPieriChange (Fin.val ∘ schubertPieriWord hp B) (Fin.val ∘ b.val) j)
    (hJ : j ≠ ⟨0,hp₀⟩)
    (s : PieriStageSuccessor (schubertPieriWord hp B) b.val j) (y : Frames n)
    (hy : (parameterFrameMatrix y 1).det ≠ 0) :
    let a := schubertPieriWord hp B
    let z : Fin p := ⟨0,hp₀⟩
    let L := schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B b).val C
    let c := boundedPieriNextWord (Fin.val ∘ a) b (pieriStageSuccessorEquivBoundedNextIndex a b j hFirst s)
    let O := pieriStageOmissions a (strictAnti_schubertPieriWord hp B) z (d-(t+1)) ((Nat.sub_le _ _).trans hd)
    schubertPieriLayerFiber hp₀ hp A B C hd (Nat.succ_le_of_lt ht) c s.val.2 y =
      schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O y := by
  classical
  let a := schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  let L := schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B b).val C
  let c := boundedPieriNextWord (Fin.val ∘ a) b (pieriStageSuccessorEquivBoundedNextIndex a b j hFirst s)
  let q := d-(t+1)
  let ha := strictAnti_schubertPieriWord hp B
  let hQ : q ≤ n-p := (Nat.sub_le _ _).trans hd
  let O := pieriStageOmissions a ha z q hQ
  change schubertPieriLayerFiber hp₀ hp A B C hd (Nat.succ_le_of_lt ht) c s.val.2 y =
    schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 s.val.2 O y
  have hc : c.val = s.val.1 := pieriStageSuccessorEquivBoundedNextIndex_word a b j hFirst s
  have hChild := pieriStageChildPositions_eq_labeledTriple hp A B C b c
  change pieriStageChildPositions L c.val =
    schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B c).val C at hChild
  by_cases hs : s.val.2 = z
  · have hzj : z < j := by
      change 0 < j.val
      exact Nat.pos_of_ne_zero (fun h ↦ hJ (Fin.ext h))
    have hHead : b.val z = a z := Fin.ext (hFirst.2 z hzj).symm
    have hInc' : Fin.val ∘ s.val.1 = pieriIncrement (Fin.val ∘ b.val) z := hs ▸ s.property.2.1
    have hInc : Fin.val ∘ c.val = pieriIncrement (Fin.val ∘ b.val) z := by rw [hc]; exact hInc'
    have hRow : (c.val z).val = (b.val z).val+1 := by
      simpa only [Function.comp_apply,pieriIncrement,ite_true] using congrFun hInc z
    have hOCard : O.card = q := card_pieriStageOmissions a ha z q hQ
    have hQC : q ≤ ((Finset.univ.image a)ᶜ).card := by
      rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ ha.injective,
        Finset.card_univ,Fintype.card_fin]
      exact hQ
    by_cases hFit : (c.val z).val+q < n
    · have hFit' : (b.val z).val+O.card+1 < n := by rw [hOCard]; omega
      have hWindow : q ≤ n-1-(a z).val := by rw [hHead] at hRow; omega
      have hOI (i : Fin n) : i ∈ O ↔ a z < i ∧ i.val ≤ (a z).val+O.card :=
        mem_pieriOmittedRows_pivotComplement_iff_of_fit a ha z rfl q hQC hWindow i
      let c' := completeFirstPieriWord a c z rfl (Nat.succ_le_of_lt ht) hFit
      have hHard : (pieriHardFirstWord b.val z O.card hFit') = c'.val := by
        have hFitQ : (b.val z).val+q+1 < n := by omega
        have hWord : pieriHardFirstWord b.val z O.card hFit' = pieriHardFirstWord b.val z q hFitQ := by
          funext i
          by_cases hi : i = z
          · subst i
            apply Fin.ext
            rw [pieriHardFirstWord_self,pieriHardFirstWord_self,hOCard]
          · rw [pieriHardFirstWord_of_ne _ _ _ hi,pieriHardFirstWord_of_ne _ _ _ hi]
        exact hWord.trans (pieriHardFirstWord_eq_completeFirstPieriWord a b c z rfl ht hInc hFitQ hFit)
      rw [schubertPieriLayerFiber_first_fit hp₀ hp A B C hd (Nat.succ_le_of_lt ht) c s.val.2 hs hFit y]
      change {w | (w,y) ∈ headFlagIncidenceSet
        (schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B c').val C) p} = _
      rw [← pieriStageChildPositions_eq_labeledTriple hp A B C b c',← hHard]
      ext w
      exact (mem_schubertPieriRelativeFiber_iff_hardHeadIncidence L a b.val ha b.property.1
        z j rfl hzj hFirst O hOI hFit' s hs y hy w).symm
    · have hSat : n-1-(a z).val ≤ q := by rw [hHead] at hRow; omega
      have hZero := schubertPieriRelativeFiber_first_eq_empty_of_sat L a b.val s.val.1 ha
        z j rfl hzj hFirst hInc' q hQC hSat y
      change schubertPieriRelativeFiber (pieriStageChildPositions L s.val.1) a s.val.1 z O y = ∅ at hZero
      rw [schubertPieriLayerFiber_first_overflow hp₀ hp A B C hd (Nat.succ_le_of_lt ht) c s.val.2 hs hFit y,
          hs, hZero]
  · rw [schubertPieriLayerFiber_relative hp₀ hp A B C hd (Nat.succ_le_of_lt ht) c s.val.2 hs y]
    change schubertPieriRelativeFiber (schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B c).val C)
      a c.val s.val.2 O y = _
    rw [← hChild,hc]

end QtSelection.LR.Horn
