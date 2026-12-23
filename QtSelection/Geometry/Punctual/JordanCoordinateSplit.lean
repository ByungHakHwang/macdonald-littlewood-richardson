import QtSelection.Geometry.Punctual.JordanCentralizerCoordinates

/-!
# The sizes and free coordinates of Jordan multiplicity blocks
-/

namespace QtSelection.Geometry.Punctual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive block sizes that occur in a chosen Jordan form. -/
abbrev JordanSize (s : ι → ℕ) := {k : ℕ // k ∈ Finset.univ.image s}

/-- The size of a specified block as an element of the set of realized sizes. -/
def jordanSize (s : ι → ℕ) (i : ι) : JordanSize s :=
  ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

omit [DecidableEq ι] in
theorem jordanSize_pos {s : ι → ℕ} (hs : ∀ i, 0 < s i) (k : JordanSize s) : 0 < k.val := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp k.property
  exact hi ▸ hs i

/-- The sum of the multiplicities of the realized sizes is the number of Jordan chains. -/
def jordanMultiplicitySigmaEquiv (s : ι → ℕ) :
    (Σ k : JordanSize s, JordanMultiplicity s k.val) ≃ ι where
  toFun v := v.2.val
  invFun i := ⟨jordanSize s i, ⟨i, rfl⟩⟩
  left_inv v := by
    rcases v with ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
    dsimp at hi
    subst k
    rfl
  right_inv _ := rfl

/-- The coordinates read by the products of equal-length multiplicity blocks. -/
def IsJordanGroupedCoordinate (s : ι → ℕ) (c : JordanCoordinate s) : Prop :=
  c.2.2.val.val = 0 ∧ s c.1 = s c.2.1

instance decidableIsJordanGroupedCoordinate (s : ι → ℕ) (c : JordanCoordinate s) :
    Decidable (IsJordanGroupedCoordinate s c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The unconstrained coordinates outside the multiplicity blocks. -/
abbrev JordanUngroupedCoordinate (s : ι → ℕ) :=
  {c : JordanCoordinate s // ¬ IsJordanGroupedCoordinate s c}

/-- The first-column entry at position zero between two equal-length blocks. -/
def jordanGroupedCoordinate (s : ι → ℕ) {k : ℕ} (hk : 0 < k)
    (i j : JordanMultiplicity s k) : JordanCoordinate s :=
  ⟨i.val, j.val, ⟨⟨0, i.property.symm ▸ hk⟩, by
    change s i.val ≤ s j.val + 0
    rw [i.property, j.property, Nat.add_zero]⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem isJordanGroupedCoordinate_jordanGroupedCoordinate (s : ι → ℕ) {k : ℕ} (hk : 0 < k)
    (i j : JordanMultiplicity s k) :
    IsJordanGroupedCoordinate s (jordanGroupedCoordinate s hk i j) :=
  ⟨rfl, i.property.trans j.property.symm⟩

/-- Equal-length multiplicity blocks correspond exactly to the grouped coordinates. -/
def jordanGroupEquiv (s : ι → ℕ) (hs : ∀ i, 0 < s i) :
    (Σ k : JordanSize s, JordanMultiplicity s k.val × JordanMultiplicity s k.val) ≃
      {c : JordanCoordinate s // IsJordanGroupedCoordinate s c} where
  toFun q := ⟨jordanGroupedCoordinate s (jordanSize_pos hs q.1) q.2.1 q.2.2,
    isJordanGroupedCoordinate_jordanGroupedCoordinate s (jordanSize_pos hs q.1) q.2.1 q.2.2⟩
  invFun c := ⟨jordanSize s c.val.1, ⟨⟨c.val.1, rfl⟩, ⟨c.val.2.1, c.property.2.symm⟩⟩⟩
  left_inv q := by
    rcases q with ⟨⟨k, hk⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp at hi
    subst k
    rfl
  right_inv c := by
    rcases c with ⟨⟨i, j, e⟩, hc⟩
    apply Subtype.ext
    apply congrArg (Sigma.mk i)
    apply congrArg (Sigma.mk j)
    apply Subtype.ext
    apply Fin.ext
    exact hc.1.symm

/-- Splitting the coordinates into unconstrained entries and multiplicity matrix entries. -/
def jordanCoordinateSumEquiv (s : ι → ℕ) (hs : ∀ i, 0 < s i) :
    (JordanUngroupedCoordinate s ⊕
      (Σ k : JordanSize s, JordanMultiplicity s k.val × JordanMultiplicity s k.val)) ≃
        JordanCoordinate s :=
  (Equiv.sumCongr (Equiv.refl _) (jordanGroupEquiv s hs)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (IsJordanGroupedCoordinate s)))

omit [DecidableEq ι] in
/-- The codimension contributed by all grouped nilpotent cones equals the number of
Jordan chains. The equality is written with addition to apply also when there are none. -/
theorem jordanNilpotence_budget (s : ι → ℕ) (hs : ∀ i, 0 < s i) :
    Fintype.card (JordanUngroupedCoordinate s) +
        (∑ k : JordanSize s,
          (Fintype.card (JordanMultiplicity s k.val) * Fintype.card (JordanMultiplicity s k.val) -
            Fintype.card (JordanMultiplicity s k.val))) + Fintype.card ι =
      Fintype.card (JordanCoordinate s) := by
  let m (k : JordanSize s) := Fintype.card (JordanMultiplicity s k.val)
  have hcard : Fintype.card ι = ∑ k : JordanSize s, m k := by
    rw [← Fintype.card_congr (jordanMultiplicitySigmaEquiv s), Fintype.card_sigma]
  have hsplit : Fintype.card (JordanCoordinate s) =
      Fintype.card (JordanUngroupedCoordinate s) + ∑ k : JordanSize s, m k * m k := by
    rw [← Fintype.card_congr (jordanCoordinateSumEquiv s hs), Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_prod, m]
  change Fintype.card (JordanUngroupedCoordinate s) +
    (∑ k : JordanSize s, (m k * m k - m k)) + Fintype.card ι = _
  rw [hcard, hsplit, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact Nat.sub_add_cancel (by nlinarith [Nat.zero_le (m k)])

end QtSelection.Geometry.Punctual
