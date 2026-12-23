import QtSelection.LR.Horn.Spectra.SchubertPieriCountRecursion
import QtSelection.LR.Horn.Spectra.SchubertPieriInitialCount
import QtSelection.LR.Horn.Spectra.SchubertPieriStageFiberPartition

/-!
# Reindexing the geometric Pieri counts

The first geometric branches are the first bounded layer. At any
later stage, the geometric successors are exactly the bounded
one-step extensions of the parent word.
-/

noncomputable section

open scoped Matrix
open TauCeti QtSelection.LR

namespace QtSelection.LR.Horn

variable {p n d t : ℕ}

/-- The original decreasing word is the zero-displacement layer. -/
def boundedPieriBaseWord (a : Fin p → Fin n) (ha : StrictAnti a) :
    BoundedPieriWord (Fin.val ∘ a) n 0 :=
  ⟨a, ⟨fun _ ↦ le_rfl, fun _ _ h ↦ ha h⟩, (Nat.add_zero _).symm⟩

private theorem boundedPieriBaseWord_unique (a : Fin p → Fin n) (ha : StrictAnti a)
    (b : BoundedPieriWord (Fin.val ∘ a) n 0) :
    b = boundedPieriBaseWord a ha := by
  have hSum : (∑ i : Fin p, ((b.val i).val - (a i).val)) = 0 := by
    rw [Finset.sum_tsub_distrib Finset.univ (f := fun i ↦ (b.val i).val)
      (g := fun i ↦ (a i).val) (fun i _ ↦ b.property.1.1 i)]
    have h := b.property.2
    change ∑ i, (b.val i).val = (∑ i, (a i).val) + 0 at h
    rw [h, Nat.add_zero, Nat.sub_self]
  apply Subtype.ext
  funext i
  apply Fin.ext
  change (b.val i).val = (a i).val
  have hSingle := Finset.single_le_sum (f := fun i ↦ (b.val i).val-(a i).val)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hLe := b.property.1.1 i
  change (a i).val ≤ (b.val i).val at hLe
  omega

/-- The admissible initial increments enumerate the entire first layer. -/
def boundedPieriFirstWordEquiv (a : Fin p → Fin n) (ha : StrictAnti a) :
    BoundedPieriNextIndex (Fin.val ∘ a) (boundedPieriBaseWord a ha) ≃ BoundedPieriWord (Fin.val ∘ a) n 1 := by
  let e := boundedPieriNextWordEquiv (n := n) (d := 0) (Fin.val ∘ a)
  refine Equiv.ofBijective (fun i ↦ e ⟨boundedPieriBaseWord a ha,i⟩) ⟨?_,?_⟩
  · intro i j h
    have he := e.injective h
    cases he
    rfl
  · intro w
    obtain ⟨⟨b,i⟩,h⟩ := e.surjective w
    obtain rfl := boundedPieriBaseWord_unique a ha b
    exact ⟨i,h⟩

private theorem initialPieriBranch_valid (a : Fin p → Fin n) (ha : StrictAnti a)
    (O : Finset (Fin n)) {W : Submodule ℂ (Fin n → ℂ)} {j : Fin p} (h : InitialPieriBranchAt a O W j) :
    ∃ i : BoundedPieriNextIndex (Fin.val ∘ a) (boundedPieriBaseWord a ha), i.val = j := by
  obtain ⟨hInter,hFirst,hRanks,_⟩ := h
  refine ⟨⟨j,fun i ↦ ?_,hInter,hFirst⟩,rfl⟩
  change pieriIncrement (Fin.val ∘ a) j i < n
  by_contra! hN
  have hBot : pieriTail ℂ n (pieriIncrement (Fin.val ∘ a) j i) = ⊥ := by
    ext v
    rw [mem_pieriTail, Submodule.mem_bot]
    constructor
    · intro hv
      funext k
      exact hv k (k.isLt.trans_le hN)
    · rintro rfl k _
      rfl
  have hr := hRanks i
  change i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ a) j i)) at hr
  rw [hBot, inf_bot_eq, finrank_bot] at hr
  omega

/-- Invalid initial increments have empty fibres, so the actual
initial sum is the count over the first bounded layer. -/
theorem sum_initialPieriBranchFiber_eq_sum_boundedFirstLayer
    (K : Fin 4 → Finset (Fin n)) (x : Fin 3 × Fin n × Fin n → ℂ)
    (a : Fin p → Fin n) (ha : StrictAnti a) (O : Finset (Fin n))
    [Fintype (BoundedPieriWord (Fin.val ∘ a) n 1)] :
    (∑ j : Fin p, Nat.card (InitialPieriBranchFiber K x a O j)) =
      ∑ w : BoundedPieriWord (Fin.val ∘ a) n 1,
        Nat.card (InitialPieriBranchFiber K x a O ((boundedPieriFirstWordEquiv a ha).symm w).val) := by
  classical
  let e := boundedPieriFirstWordEquiv a ha
  let P (j : Fin p) : Prop := (∀ i, pieriIncrement (Fin.val ∘ a) j i < n) ∧
    PieriInterlacing (Fin.val ∘ a) (pieriIncrement (Fin.val ∘ a) j) ∧
    FirstPieriChange (Fin.val ∘ a) (pieriIncrement (Fin.val ∘ a) j) j
  let f (j : Fin p) := Nat.card (InitialPieriBranchFiber K x a O j)
  calc
    _ = ∑ j : Fin p, if P j then f j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hP : P j
      · rw [ite_eq_left hP]
      · rw [ite_eq_right hP]
        let _ : IsEmpty (InitialPieriBranchFiber K x a O j) := ⟨fun W ↦ by
          obtain ⟨i,rfl⟩ := initialPieriBranch_valid a ha O W.property.2.2.2
          exact hP i.property⟩
        exact Nat.card_of_isEmpty
    _ = ∑ j : {j : Fin p // P j}, f j.val := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) f]
    _ = _ := Fintype.sum_equiv e _ _ (fun i ↦ by simp [e,f])

/-- A positive-displacement word has a first changed position. -/
theorem exists_firstPieriChange_of_boundedPieriWord (a : Fin p → Fin n)
    (b : BoundedPieriWord (Fin.val ∘ a) n t) (ht : 0 < t) :
    ∃ i, FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b.val) i := by
  apply exists_firstPieriChange b.property.1
  intro hEq
  have hSum := congrArg (fun u : Fin p → ℕ ↦ ∑ i, u i) hEq
  change (∑ i, (b.val i).val) = ∑ i, (a i).val at hSum
  have ht' := b.property.2
  change (∑ i, (b.val i).val) = (∑ i, (a i).val)+t at ht'
  omega

/-- The geometric successor indexing is precisely the index used in
the finite count recursion. -/
def pieriStageSuccessorEquivBoundedNextIndex (a : Fin p → Fin n)
    (b : BoundedPieriWord (Fin.val ∘ a) n t) (j : Fin p)
    (hj : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b.val) j) :
    PieriStageSuccessor a b.val j ≃ BoundedPieriNextIndex (Fin.val ∘ a) b where
  toFun u := ⟨u.val.2, by
    rw [← u.property.2.1]
    exact ⟨fun i ↦ (u.val.1 i).isLt, u.property.2.2⟩⟩
  invFun i := by
    have hOrder : i.val ≤ j := by
      by_contra! hlt
      have hAt := i.property.2.2.2 j hlt
      simp only [pieriIncrement, hlt.ne, ite_false, Nat.add_zero] at hAt
      exact hj.1.ne hAt
    exact ⟨((boundedPieriNextWord (Fin.val ∘ a) b i).val,i.val), hOrder, rfl, i.property.2⟩
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      have h := congrFun u.property.2.1 i
      exact h.symm
    · rfl
  right_inv i := Subtype.ext rfl

@[simp] theorem pieriStageSuccessorEquivBoundedNextIndex_word (a : Fin p → Fin n)
    (b : BoundedPieriWord (Fin.val ∘ a) n t) (j : Fin p)
    (hj : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b.val) j) (u : PieriStageSuccessor a b.val j) :
    (boundedPieriNextWord (Fin.val ∘ a) b (pieriStageSuccessorEquivBoundedNextIndex a b j hj u)).val = u.val.1 := by
  funext i
  exact Fin.ext (congrFun u.property.2.1 i).symm

/-- The middle positions of a child triple are the head slots of its
new bounded word label. The two other flags are identical. -/
theorem pieriStageChildPositions_eq_labeledTriple (hp : p ≤ n) (A B C : SchubertLabel n p)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t)
    (c : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n d) :
    pieriStageChildPositions
      (schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B b).val C) c.val =
      schubertTripleHeadIndices hp A (schubertPieriWordEquivHorizontalCover hp B c).val C := by
  funext i
  fin_cases i
  · simp [pieriStageChildPositions, schubertTripleHeadIndices]
  · exact (pieriStageChildPositions_middle _ _).trans (headSlots_schubertPieriWordEquivHorizontalCover hp B c).symm
  · simp [pieriStageChildPositions, schubertTripleHeadIndices]

/-- The actual triple chart at a bounded word has exactly as many
excess coordinates as there are boxes left to specialize. -/
theorem card_schubertFrameVariable_labeledPieriWord (hp : p ≤ n) (A B C : SchubertLabel n p)
    (hD : C.val.card = A.val.card + B.val.card + d) (ht : t ≤ d)
    (b : BoundedPieriWord (Fin.val ∘ schubertPieriWord hp B) n t) :
    let M := (schubertPieriWordEquivHorizontalCover hp B b).val
    let K := schubertTripleHeadIndices hp A M C
    Fintype.card (SchubertFrameVariable (terminalSchubertReference n p) K) =
      Fintype.card (Fin 3 × Fin n × Fin n) + (d-t) := by
  intro M K
  apply card_schubertFrameVariable_terminal_of_degree_excess K (card_schubertTripleHeadIndices hp A M C) hp
  rw [Fin.sum_univ_three,Fintype.card_fin]
  change p*(n-p) + ((pi (schubertLabelSlots hp (schubertLabelDual hp A))).card +
      (pi (schubertLabelSlots hp (schubertLabelDual hp M))).card +
      (pi (schubertLabelSlots hp C)).card) = 3*(p*(n-p)) + (d-t)
  simp only [pi_schubertLabelSlots]
  have hA := card_schubertLabel_add_dual hp A
  have hM := card_schubertLabel_add_dual hp M
  have hSize : M.val.card = B.val.card+t := (schubertPieriWordEquivHorizontalCover hp B b).property.2
  omega

end QtSelection.LR.Horn
