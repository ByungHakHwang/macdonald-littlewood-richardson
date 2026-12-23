import QtSelection.LR.Horn.Spectra.SchubertPieriInitialFiber
import QtSelection.LR.Horn.Spectra.SchubertHeadIncidenceSpecialization

/-!
# Counting the initial Pieri fibre by its branches

If each branch has exact rank at the other prospective shifted pivots,
their fibres are disjoint. Local inverses at the specialized four-frame
fibre then identify the sum of the branch sizes with the generic count.
-/

noncomputable section

open Set
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p d : ℕ}

private abbrev Vec (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Frames (k n : ℕ) := Fin k × Fin n × Fin n → ℂ

/-- The initial branch specified by its changed original pivot. -/
def InitialPieriBranchAt (a : Fin p → Fin n) (O : Finset (Fin n))
    (W : Submodule ℂ (Vec n)) (j : Fin p) : Prop :=
  let α := fun i ↦ (a i).val
  let F := pieriTail ℂ n
  let M := flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ
  PieriInterlacing α (pieriIncrement α j) ∧
    FirstPieriChange α (pieriIncrement α j) j ∧
    (∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ F (pieriIncrement α j i))) ∧
    (W ⊓ F (α j+1)) ⊓ M ≠ ⊥

private abbrev Read (x : Frames 3 n) (W : Submodule ℂ (Vec n)) :=
  (W.map (parameterFrameMatrix x 1).mulVecLin).map (pieriReverseRead n)

/-- The planes in one initial branch with the two other Schubert
conditions retained. -/
abbrev InitialPieriBranchFiber (K : Fin 4 → Finset (Fin n)) (x : Frames 3 n)
    (a : Fin p → Fin n) (O : Finset (Fin n)) (j : Fin p) :=
  {W : Submodule ℂ (Vec n) // Module.finrank ℂ W = p ∧
    (∀ k ≤ n, (K 0 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
      ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x 0).mulVecLin)) ∧
    (∀ k ≤ n, (K 3 ∩ spectralPrefix n k).card ≤ Module.finrank ℂ
      ↥(W ⊓ (coordinateHead n k).comap (parameterFrameMatrix x 2).mulVecLin)) ∧
    InitialPieriBranchAt a O (Read x W) j}

/-- Other-pivot exactness sufficient to make the initial branches
disjoint. -/
def InitialPieriBranchesSeparate (K : Fin 4 → Finset (Fin n)) (x : Frames 3 n)
    (a : Fin p → Fin n) (O : Finset (Fin n)) : Prop :=
  ∀ j (W : InitialPieriBranchFiber K x a O j) i, i ≠ j →
    Module.finrank ℂ ↥(Read x W.val ⊓ pieriTail ℂ n ((a i).val+1)) ≤ i.val

/-- The exact initial four-flag fibre is a disjoint union of the
relative branches. -/
def initialPieriSpecialFiberEquiv (hp : p ≤ n) (hp₀ : 0 < p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (x : Frames 3 n) (G : Square n) (hG : G.det ≠ 0)
    (hF : (parameterFrameMatrix x 1).det ≠ 0)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (O : Finset (Fin n))
    (hSpec : (coordinateHead n (n-p+1-d)).comap G.mulVecLin =
      (flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ).comap
        ((pieriReverseRead n).comp (parameterFrameMatrix x 1).mulVecLin))
    (hSep : InitialPieriBranchesSeparate (schubertQuadrupleHeadIndices hp A B R C) x a O) :
    (Σ j : Fin p, InitialPieriBranchFiber (schubertQuadrupleHeadIndices hp A B R C) x a O j) ≃
      HeadFlagIncidenceFiber (schubertQuadrupleHeadIndices hp A B R C) p (insertThirdIncidenceFrame x G) := by
  let K := schubertQuadrupleHeadIndices hp A B R C
  let X := Σ j : Fin p, InitialPieriBranchFiber K x a O j
  let Y := HeadFlagIncidenceFiber K p (insertThirdIncidenceFrame x G)
  let hIff (W : Submodule ℂ (Vec n)) (hW : Module.finrank ℂ W = p) :=
    quadrupleIncidence_iff_initialPieriBranches hp hp₀ A B R C hR x G hG hF a ha hSlots O hSpec W hW
  let f (u : X) : Y := ⟨u.2.val,u.2.property.1,(hIff _ u.2.property.1).mpr
    ⟨u.2.property.2.1,u.2.property.2.2.1,u.1,u.2.property.2.2.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨j,W⟩ ⟨k,V⟩ hEq
    have hWV : W.val = V.val := congrArg Subtype.val hEq
    have hjk : j = k := by
      by_contra hne
      have hBound := hSep k V j hne
      rw [← hWV] at hBound
      have hRank := W.property.2.2.2.2.2.1 j
      rw [pieriIncrement, ite_eq_left rfl] at hRank
      exact (Nat.not_succ_le_self j.val) (hRank.trans hBound)
    subst k
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hWV))
  · intro W
    obtain ⟨h0,h3,j,hj⟩ := (hIff _ W.property.1).mp W.property.2
    exact ⟨⟨j,⟨W.val,W.property.1,h0,h3,hj⟩⟩,Subtype.ext rfl⟩

/-- A finite, locally regular initial fibre computes the arbitrary
four-flag enumerative count as a sum of the relative branch counts. -/
theorem headFlagIntersectionNumber_eq_sum_initialPieriBranches (hp : p ≤ n) (hp₀ : 0 < p)
    (A B R C : SchubertLabel n p) (hR : R.val = rowShape d)
    (hDeg : C.val.card = A.val.card + B.val.card + R.val.card)
    (x : Frames 3 n) (G : Square n) (hG : G.det ≠ 0)
    (hF : (parameterFrameMatrix x 1).det ≠ 0)
    (a : Fin p → Fin n) (ha : StrictAnti a)
    (hSlots : pieriWordHeadPositions a = schubertLabelSlots hp (schubertLabelDual hp B))
    (O : Finset (Fin n))
    (hSpec : (coordinateHead n (n-p+1-d)).comap G.mulVecLin =
      (flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ).comap
        ((pieriReverseRead n).comp (parameterFrameMatrix x 1).mulVecLin))
    (hSep : InitialPieriBranchesSeparate (schubertQuadrupleHeadIndices hp A B R C) x a O)
    (hFinite : ∀ j, Finite (InitialPieriBranchFiber (schubertQuadrupleHeadIndices hp A B R C) x a O j))
    (hLocal :
      let K := schubertQuadrupleHeadIndices hp A B R C
      ∀ z : headFlagIncidenceSet K p, z.val.2 = insertThirdIncidenceFrame x G →
        ∃ U : OpenPartialHomeomorph (headFlagIncidenceSet K p) (Frames 4 n),
          z ∈ U.source ∧ EqOn U (fun w : headFlagIncidenceSet K p ↦ w.val.2) U.source) :
    headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
      (card_schubertQuadrupleHeadIndices hp A B R C) hp
      (schubertQuadrupleHeadIndices_degree_bound hp A B R C hDeg) =
        ∑ j : Fin p, Nat.card (InitialPieriBranchFiber (schubertQuadrupleHeadIndices hp A B R C) x a O j) := by
  let K := schubertQuadrupleHeadIndices hp A B R C
  let y := insertThirdIncidenceFrame x G
  let e := (initialPieriSpecialFiberEquiv hp hp₀ A B R C hR x G hG hF a ha hSlots O hSpec hSep).trans
    (headFlagIncidenceFiberEquiv K p y).symm
  let _ : ∀ j : Fin p, Finite (InitialPieriBranchFiber K x a O j) := hFinite
  have hFin := Finite.of_equiv _ e
  exact (card_compactHeadFlagIncidence_eq_headFlagIntersectionNumber K _ hp
    (schubertQuadrupleHeadIndices_degree_bound hp A B R C hDeg) y hFin hLocal).symm.trans
    ((Nat.card_congr e).symm.trans Nat.card_sigma)

end QtSelection.LR.Horn
