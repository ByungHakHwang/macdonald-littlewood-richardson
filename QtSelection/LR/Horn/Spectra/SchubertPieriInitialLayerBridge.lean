import QtSelection.LR.Horn.Spectra.SchubertPieriGenericInitialSum
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialBranchComparison
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialWindow
import QtSelection.LR.Horn.Spectra.SchubertPieriLayerFiber

/-!
# Initial branches in the stationary Pieri family

The initial branch at a bounded word is its stationary first-layer
fibre. This gives the initial count equation for the same stationary
counts as in the later layers.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d t : ℕ}

private abbrev FrameIndex (n : ℕ) := Fin 3 × Fin n × Fin n
private abbrev Frames (n : ℕ) := FrameIndex n → ℂ

theorem boundedPieriFirstWordEquiv_symm_increment (a : Fin p → Fin n) (ha : StrictAnti a)
    (w : BoundedPieriWord (Fin.val ∘ a) n 1) :
    Fin.val ∘ w.val = pieriIncrement (Fin.val ∘ a) ((boundedPieriFirstWordEquiv a ha).symm w).val := by
  let e := boundedPieriFirstWordEquiv a ha
  have h : boundedPieriNextWord (Fin.val ∘ a) (boundedPieriBaseWord a ha) (e.symm w) = w := e.apply_symm_apply w
  exact (congrArg (fun x : BoundedPieriWord (Fin.val ∘ a) n 1 ↦ Fin.val ∘ x.val) h).symm

theorem firstPieriChange_boundedFirstWord (a : Fin p → Fin n) (ha : StrictAnti a)
    (w : BoundedPieriWord (Fin.val ∘ a) n 1) :
    FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ w.val) ((boundedPieriFirstWordEquiv a ha).symm w).val := by
  rw [boundedPieriFirstWordEquiv_symm_increment a ha w]
  exact ((boundedPieriFirstWordEquiv a ha).symm w).property.2.2

private theorem initialPieriSuccessorPositions_eq_labeledTriple (hp : p ≤ n)
    (A B R C : SchubertLabel n p) (w : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t) :
    initialPieriSuccessorPositions (schubertQuadrupleHeadIndices hp A B R C) w.val =
      schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B w).val C := by
  funext i
  fin_cases i
  · rfl
  · exact (headSlots_schubertPieriWordEquivHorizontalCover hp B w).symm
  · rfl

/-- An initial branch and its stationary first-layer fibre have the
same cardinality, including the saturated first branch. -/
theorem card_initialPieriBranchFiber_eq_card_schubertPieriLayerFiber
    (hp₀ : 0 < p) (hp : p ≤ n) (A B R C : SchubertLabel n p) (hd : d ≤ n-p) (hD : 0 < d)
    (w : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n 1)
    (x : Frames n) (hF : (parameterFrameMatrix x 1).det ≠ 0) :
    let a := schubertPieriWord hp B
    let ha := strictAnti_schubertPieriWord hp B
    let z : Fin p := ⟨0,hp₀⟩
    let O := pieriStageOmissions a ha z (d-1) ((Nat.sub_le _ _).trans hd)
    let k := ((boundedPieriFirstWordEquiv a ha).symm w).val
    Nat.card (InitialPieriBranchFiber (schubertQuadrupleHeadIndices hp A B R C) x a O k) =
      Nat.card (schubertPieriLayerFiber hp₀ hp A B C hd hD w k x) := by
  dsimp only
  let a := schubertPieriWord hp B
  let ha := strictAnti_schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  let O := pieriStageOmissions a ha z (d-1) ((Nat.sub_le _ _).trans hd)
  let k := ((boundedPieriFirstWordEquiv a ha).symm w).val
  let L := schubertQuadrupleHeadIndices hp A B R C
  change Nat.card (InitialPieriBranchFiber L x a O k) =
    Nat.card (schubertPieriLayerFiber hp₀ hp A B C hd hD w k x)
  have hInc := boundedPieriFirstWordEquiv_symm_increment a ha w
  by_cases hJ : k = z
  · have hStep : Fin.val ∘ w.val = pieriIncrement (Fin.val ∘ a) z := by
      change Fin.val ∘ w.val = pieriIncrement (Fin.val ∘ a) k at hInc
      rwa [hJ] at hInc
    have hFirst : (w.val z).val = (a z).val+1 := by
      simpa only [Function.comp_apply,pieriIncrement,ite_true] using congrFun hStep z
    have hQ : d-1 ≤ ((Finset.univ.image a)ᶜ).card := by
      rw [Finset.card_compl,Fintype.card_fin,Finset.card_image_of_injective _ ha.injective,
        Finset.card_univ,Fintype.card_fin]
      exact (Nat.sub_le _ _).trans hd
    by_cases hFit : (w.val z).val+(d-1) < n
    · have hRoom : (a z).val+(d-1)+1 < n := by omega
      let b := pieriHardFirstWord a z (d-1) hRoom
      let c := completeFirstPieriWord a w z rfl hD hFit
      have hC : b = c.val :=
        pieriHardFirstWord_eq_completeFirstPieriWord a (boundedPieriBaseWord a ha) w z rfl hD hStep hRoom hFit
      have hTail : pieriTail ℂ n ((a z).val+1) ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ =
          pieriTail ℂ n (b z).val := by
        change _ = pieriTail ℂ n ((pieriHardFirstWord a z (d-1) hRoom z).val)
        rw [pieriHardFirstWord_self]
        exact pieriTail_inf_initialOmittedWindow_eq_tail a ha z rfl (d-1) hQ (by omega)
      have hShift : (a z).val+1 ≤ (b z).val := by
        change _ ≤ (pieriHardFirstWord a z (d-1) hRoom z).val
        rw [pieriHardFirstWord_self]
        omega
      have hB : StrictAnti b := strictAnti_pieriHardFirstWord a z rfl (d-1) hRoom ha
      have hOther (i : Fin p) (hi : i ≠ z) : b i = a i := pieriHardFirstWord_of_ne a (d-1) hRoom hi
      have hCount := Nat.card_congr (initialHardPieriBranchFiberEquiv L x hF a b ha hB z rfl O hOther hShift hTail)
      rw [hC, initialPieriSuccessorPositions_eq_labeledTriple hp A B R C c] at hCount
      rw [hJ, schubertPieriLayerFiber_first_fit hp₀ hp A B C hd hD w z rfl hFit x]
      exact hCount.trans (Nat.card_congr (headFlagIncidenceFiberEquiv _ p x).symm)
    · have hSat : n-1-(a z).val ≤ d-1 := by omega
      rw [hJ, schubertPieriLayerFiber_first_overflow hp₀ hp A B C hd hD w z rfl hFit x]
      let _ : IsEmpty (InitialPieriBranchFiber L x a O z) :=
        isEmpty_initialPieriBranchFiber_of_saturatedWindow L x a ha z rfl (d-1) hQ hSat
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  · have hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ w.val) := w.property.1
    have hb : StrictAnti w.val := fun _ _ hij ↦ hInter.strictAnti hij
    have hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ w.val) k := firstPieriChange_boundedFirstWord a ha w
    have hCount := Nat.card_congr (initialRelativePieriBranchFiberEquiv L x hF a w.val hb k O
      (congrFun hInc) hInter hFirst)
    rw [schubertPieriLayerFiber_relative hp₀ hp A B C hd hD w k hJ x]
    rwa [initialPieriSuccessorPositions_eq_labeledTriple hp A B R C w] at hCount

/-- The initial four-flag sum becomes the stationary first-layer sum
on a common principal open of the retained frames. -/
theorem schubertPieriInitialCount_eq_sum_stationaryFirstLayer
    (hp₀ : 0 < p) (hp : p ≤ n) (A B R C : SchubertLabel n p) (hd : d ≤ n-p) (hD : 0 < d)
    [Fintype (BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n 1)]
    (fourCount : ℕ) (firstCount : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n 1 → ℕ)
    (hInitial :
      let a := schubertPieriWord hp B
      let ha := strictAnti_schubertPieriWord hp B
      let O := pieriStageOmissions a ha ⟨0,hp₀⟩ (d-1) ((Nat.sub_le _ _).trans hd)
      ∃ f : MvPolynomial (FrameIndex n) ℂ, f ≠ 0 ∧ ∀ x : Frames n, MvPolynomial.eval x f ≠ 0 →
        fourCount = ∑ j : Fin p, Nat.card (InitialPieriBranchFiber (schubertQuadrupleHeadIndices hp A B R C) x a O j))
    (hCounts : ∀ w : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n 1,
      let k := ((boundedPieriFirstWordEquiv (schubertPieriWord hp B) (strictAnti_schubertPieriWord hp B)).symm w).val
      ∃ f : MvPolynomial (FrameIndex n) ℂ, f ≠ 0 ∧ ∀ x : Frames n, MvPolynomial.eval x f ≠ 0 →
        Nat.card (schubertPieriLayerFiber hp₀ hp A B C hd hD w k x) = firstCount w) :
    fourCount = ∑ w : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n 1, firstCount w := by
  apply schubertPieriGenericInitialSum_eq_boundedLayer (schubertQuadrupleHeadIndices hp A B R C)
    (schubertPieriWord hp B) (strictAnti_schubertPieriWord hp B)
    (pieriStageOmissions (schubertPieriWord hp B) (strictAnti_schubertPieriWord hp B)
      ⟨0,hp₀⟩ (d-1) ((Nat.sub_le _ _).trans hd)) fourCount firstCount hInitial
  intro w
  obtain ⟨f,hf,h⟩ := hCounts w
  let g := frameDetPolynomial (n := n) (1 : Fin 3)
  have hg : g ≠ 0 := by
    let xId : Frames n := fun u ↦ (1 : Matrix (Fin n) (Fin n) ℂ) u.2.1 u.2.2
    have hI : parameterFrameMatrix xId 1 = 1 := rfl
    have hEval : MvPolynomial.eval xId g = 1 := by
      change MvPolynomial.eval xId (frameDetPolynomial (1 : Fin 3)) = 1
      rw [eval_frameDetPolynomial,hI,Matrix.det_one]
    exact fun hz ↦ zero_ne_one (hz ▸ hEval)
  refine ⟨f*g,mul_ne_zero hf hg,fun x hx ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hx
  have hDet : (parameterFrameMatrix x 1).det ≠ 0 := by
    rw [← eval_frameDetPolynomial]
    exact hx.2
  exact (card_initialPieriBranchFiber_eq_card_schubertPieriLayerFiber hp₀ hp A B R C hd hD w x hDet).trans (h x hx.1)

end QtSelection.LR.Horn
