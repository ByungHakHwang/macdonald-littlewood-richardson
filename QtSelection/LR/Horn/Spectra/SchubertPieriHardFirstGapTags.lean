import QtSelection.LR.Horn.Spectra.SchubertPieriHardFirstDegree

/-!
# Geometric indexing of the hard first gaps

The old pivot supplies the scalar residual entry. The other gap rows
are precisely the omitted coordinates read by the relative equations.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

private def hardFirstGapOffset (b : Fin p → Fin n) (z : Fin p) (O : Finset (Fin n))
    (hO : ∀ i : Fin n, i ∈ O ↔ b z < i ∧ i.val ≤ (b z).val+O.card) :
    Unit ⊕ O → Fin (O.card+1)
  | .inl _ => 0
  | .inr r => ⟨r.val.val-(b z).val, by have hr := ((hO r.val).mp r.property).2; omega⟩

private theorem hardFirstGapOffset_add (b : Fin p → Fin n) (z : Fin p) (O : Finset (Fin n))
    (hO : ∀ i : Fin n, i ∈ O ↔ b z < i ∧ i.val ≤ (b z).val+O.card) (r : O) :
    (b z).val + (hardFirstGapOffset b z O hO (.inr r)).val = r.val.val :=
  Nat.add_sub_of_le (show (b z).val ≤ r.val.val from ((hO r.val).mp r.property).1.le)

private theorem hardFirstGapOffset_bijective (b : Fin p → Fin n) (z : Fin p) (O : Finset (Fin n))
    (hO : ∀ i : Fin n, i ∈ O ↔ b z < i ∧ i.val ≤ (b z).val+O.card)
    (hFit : (b z).val+O.card+1 < n) : Function.Bijective (hardFirstGapOffset b z O hO) := by
  constructor
  · intro x y h
    have he := congrArg (fun k : Fin (O.card+1) ↦ (b z).val+k.val) h
    have hPositive (r : O) : (b z).val < r.val.val := ((hO r.val).mp r.property).1
    rcases x with x | x <;> rcases y with y | y
    · cases x
      cases y
      rfl
    · rw [hardFirstGapOffset_add] at he
      exact ((hPositive y).ne (show (b z).val = y.val.val from he)).elim
    · rw [hardFirstGapOffset_add] at he
      exact ((hPositive x).ne (show x.val.val = (b z).val from he).symm).elim
    · rw [hardFirstGapOffset_add, hardFirstGapOffset_add] at he
      exact congrArg Sum.inr (Subtype.ext (Fin.ext he))
  · intro k
    by_cases hk : k = 0
    · subst k
      exact ⟨.inl (),rfl⟩
    · let u := (pieriHardFirstGapRow b z O.card hFit k).rev
      have hu : u.val = (b z).val+k.val := rev_val_pieriHardFirstGapRow b z O.card hFit k
      have hk₀ : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hk₁ := k.isLt
      have hMem : u ∈ O := (hO u).mpr
        ⟨show (b z).val < u.val from by omega,by omega⟩
      refine ⟨.inr ⟨u,hMem⟩,Fin.ext ?_⟩
      change u.val-(b z).val = k.val
      omega

theorem orderEmbOfFin_eq_pieriHardFirstWord (T : Finset (Fin n)) (hT : T.card = p)
    (b : Fin p → Fin n) (hb : StrictAnti b) (z : Fin p) (hz : z.val = 0) (q : ℕ)
    (hFit : (b z).val+q+1 < n)
    (hWord : T = pieriWordHeadPositions (pieriHardFirstWord b z q hFit)) :
    T.orderEmbOfFin hT = fun i ↦ (pieriHardFirstWord b z q hFit i).rev := by
  subst T
  exact orderEmbOfFin_pieriWordHeadPositions _ (strictAnti_pieriHardFirstWord b z hz q hFit hb) hT

/-- Tag the gap coordinates by the old pivot and the omitted rows. The
target uses the actual normalized pivot order of the hard child. -/
def pieriHardFirstGapTaggedEquiv (T : Finset (Fin n)) (hT : T.card = p)
    (b : Fin p → Fin n) (hb : StrictAnti b) (z : Fin p) (hz : z.val = 0) (O : Finset (Fin n))
    (hO : ∀ i : Fin n, i ∈ O ↔ b z < i ∧ i.val ≤ (b z).val+O.card)
    (hFit : (b z).val+O.card+1 < n)
    (hWord : T = pieriWordHeadPositions (pieriHardFirstWord b z O.card hFit)) :
    Unit ⊕ O ≃ PieriPivotGap (fun i ↦ (b i).rev) (T.orderEmbOfFin hT) := by
  let e := Equiv.ofBijective _ (hardFirstGapOffset_bijective b z O hO hFit)
  let t := fun i ↦ (pieriHardFirstWord b z O.card hFit i).rev
  have hOrder : T.orderEmbOfFin hT = t := orderEmbOfFin_eq_pieriHardFirstWord T hT b hb z hz O.card hFit hWord
  let E : PieriPivotGap (fun i ↦ (b i).rev) t ≃ PieriPivotGap (fun i ↦ (b i).rev) (T.orderEmbOfFin hT) :=
    Equiv.subtypeEquivRight fun i ↦ by rw [congrFun hOrder i.1]
  exact (e.trans (pieriHardFirstGapEquiv b z O.card hFit)).trans E

@[simp] theorem pieriHardFirstGapTaggedEquiv_old (T : Finset (Fin n)) (hT : T.card = p)
    (b : Fin p → Fin n) (hb : StrictAnti b) (z : Fin p) (hz : z.val = 0) (O : Finset (Fin n))
    (hO : ∀ i : Fin n, i ∈ O ↔ b z < i ∧ i.val ≤ (b z).val+O.card)
    (hFit : (b z).val+O.card+1 < n)
    (hWord : T = pieriWordHeadPositions (pieriHardFirstWord b z O.card hFit)) :
    (pieriHardFirstGapTaggedEquiv T hT b hb z hz O hO hFit hWord (.inl ())).val = (z,(b z).rev) := by
  change (z,pieriHardFirstGapRow b z O.card hFit (hardFirstGapOffset b z O hO (.inl ()))) = (z,(b z).rev)
  have hRow : pieriHardFirstGapRow b z O.card hFit (hardFirstGapOffset b z O hO (.inl ())) = (b z).rev := by
    apply Fin.rev_injective
    apply Fin.ext
    simp only [rev_val_pieriHardFirstGapRow, Fin.rev_rev, hardFirstGapOffset, Fin.val_zero, Nat.add_zero]
  exact congrArg (Prod.mk z) hRow

@[simp] theorem pieriHardFirstGapTaggedEquiv_omitted (T : Finset (Fin n)) (hT : T.card = p)
    (b : Fin p → Fin n) (hb : StrictAnti b) (z : Fin p) (hz : z.val = 0) (O : Finset (Fin n))
    (hO : ∀ i : Fin n, i ∈ O ↔ b z < i ∧ i.val ≤ (b z).val+O.card)
    (hFit : (b z).val+O.card+1 < n)
    (hWord : T = pieriWordHeadPositions (pieriHardFirstWord b z O.card hFit)) (r : O) :
    (pieriHardFirstGapTaggedEquiv T hT b hb z hz O hO hFit hWord (.inr r)).val = (z,r.val.rev) := by
  change (z,pieriHardFirstGapRow b z O.card hFit (hardFirstGapOffset b z O hO (.inr r))) = (z,r.val.rev)
  have hRow : pieriHardFirstGapRow b z O.card hFit (hardFirstGapOffset b z O hO (.inr r)) = r.val.rev := by
    apply Fin.rev_injective
    apply Fin.ext
    simpa only [rev_val_pieriHardFirstGapRow, Fin.rev_rev] using hardFirstGapOffset_add b z O hO r
  exact congrArg (Prod.mk z) hRow

end QtSelection.LR.Horn
