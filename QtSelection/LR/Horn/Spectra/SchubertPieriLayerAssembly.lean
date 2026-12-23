import QtSelection.LR.Horn.Spectra.SchubertPieriInitialLayerBridge
import QtSelection.LR.Horn.Spectra.SchubertPieriLayerHardStep

/-!
# Assembling the stationary Pieri counts

The same stationary fibre counts satisfy the initial, transition, and
terminal equations. The first changed position is unique in each
positive-displacement word, so every equation uses the same count.
-/

noncomputable section

open QtSelection.LR

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

/-- The canonical initial branch count and stationary one-step counts
give the full finite Pieri recursion. -/
theorem nonempty_schubertPieriLayerCounts_of_initialCount
    (hp₀ : 0 < p) (hp : p ≤ n) (A B R C : SchubertLabel n p) (hd : d ≤ n-p) (hD : 0 < d)
    (hR : R.val = rowShape d) (hDeg : C.val.card = A.val.card+B.val.card+R.val.card)
    (hInitial :
      let a := schubertPieriWord hp B
      let ha := strictAnti_schubertPieriWord hp B
      let O := pieriStageOmissions a ha ⟨0,hp₀⟩ (d-1) ((Nat.sub_le _ _).trans hd)
      let K := schubertQuadrupleHeadIndices hp A B R C
      ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ x, MvPolynomial.eval x f ≠ 0 →
        headFlagIntersectionNumber K (card_schubertQuadrupleHeadIndices hp A B R C) hp
          (schubertQuadrupleHeadIndices_degree_bound hp A B R C hDeg) =
          ∑ j : Fin p, Nat.card (InitialPieriBranchFiber K x a O j)) :
    Nonempty (SchubertPieriLayerCounts hp A B R C d hDeg) := by
  classical
  let _ := schubertLabelFintype hp
  let a := schubertPieriWord hp B
  let ha := strictAnti_schubertPieriWord hp B
  let z : Fin p := ⟨0,hp₀⟩
  let W (t : ℕ) := BoundedPieriWord (Fin.val ∘ a) n t
  let N {t : ℕ} (b : W t) := BoundedPieriNextIndex (Fin.val ∘ a) b
  have hSize : C.val.card = A.val.card+B.val.card+d := by
    simpa only [hR,rowShape_card] using hDeg
  choose j hJ using fun (t : ℕ) (ht : 0 < t) (b : W t) ↦
    exists_firstPieriChange_of_boundedPieriWord a b ht
  have hGeneric (t : ℕ) (ht : 0 < t ∧ t ≤ d) (b : W t) :
      ∃ m : ℕ, PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd ht.2 b (j t ht.1 b)) m := by
    obtain ⟨f,m,hf,hMain⟩ := exists_principal_open_const_card_schubertPieriLayerFiber
      hp₀ hp A B C hd ht.2 hSize b (j t ht.1 b) (hJ t ht.1 b)
    exact ⟨m,f,hf,fun y hy ↦ (hMain y hy).2⟩
  choose m hm using hGeneric
  let count (t : ℕ) (b : W t) := if ht : 0 < t ∧ t ≤ d then m t ht b else 0
  have hCount (t : ℕ) (ht : 0 < t ∧ t ≤ d) (b : W t) :
      PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd ht.2 b (j t ht.1 b)) (count t b) := by
    simpa only [count,dite_eq_left ht] using hm t ht b
  refine ⟨⟨count,?_,?_,?_⟩⟩
  · apply schubertPieriInitialCount_eq_sum_stationaryFirstLayer hp₀ hp A B R C hd hD _ (count 1) hInitial
    intro b
    dsimp only
    have hId := (hJ 1 Nat.one_pos b).index_eq (firstPieriChange_boundedFirstWord a ha b)
    rw [← hId]
    exact hCount 1 ⟨Nat.one_pos,hD⟩ b
  · intro t ht htD b
    let pPos : 0 < t := ht
    let cPos : 0 < t+1 := Nat.zero_lt_succ t
    let k := j t pPos b
    let f (i : N b) := count (t+1) (boundedPieriNextWord (Fin.val ∘ a) b i)
    have hParent : PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd htD.le b k) (count t b) :=
      hCount t ⟨pPos,htD.le⟩ b
    have hChildren (i : N b) : PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd
        (Nat.succ_le_of_lt htD) (boundedPieriNextWord (Fin.val ∘ a) b i) i.val) (f i) := by
      let c := boundedPieriNextWord (Fin.val ∘ a) b i
      have hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ c.val) i.val := i.property.2.2
      have hId := (hJ (t+1) cPos c).index_eq hFirst
      change PieriPrincipalCard (schubertPieriLayerFiber hp₀ hp A B C hd (Nat.succ_le_of_lt htD) c i.val)
        (count (t+1) c)
      rw [← hId]
      exact hCount (t+1) ⟨cPos,Nat.succ_le_of_lt htD⟩ c
    change count t b = ∑ i : N b, f i
    have hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b.val) k := hJ t pPos b
    by_cases hK : k = z
    · rw [hK] at hFirst hParent
      exact schubertPieriLayerCount_step_first hp₀ hp A B C hd htD hSize b hFirst _ f hParent hChildren
    · exact schubertPieriLayerCount_step_relative hp₀ hp A B C hd htD hSize b k hFirst hK _ f hParent hChildren
  · intro b
    exact schubertPieriLayerTerminalCount_eq_schubertIntersectionNumber hp₀ hp A B C hd hSize b
      (j d hD b) (hJ d hD b) (count d b) (hCount d ⟨hD,le_rfl⟩ b)

end QtSelection.LR.Horn
