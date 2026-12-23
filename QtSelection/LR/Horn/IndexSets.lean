module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Horn index sets and rectangular complements

Positions are represented by `Fin g`, so position `x` corresponds to the
one-based index `x.val + 1`. The diagram `pi` records pairs with the
unselected position before the selected position. The diagram `tau` records
the reverse inequality.
-/

public section

namespace QtSelection.LR.Horn

/-- The increasing enumeration of the chosen positions. -/
@[expose]
def position {g : ℕ} (X : Finset (Fin g)) : Fin X.card ↪o Fin g :=
  X.orderEmbOfFin rfl

@[simp] theorem position_mem {g : ℕ} (X : Finset (Fin g)) (i : Fin X.card) :
    position X i ∈ X :=
  X.orderEmbOfFin_mem rfl i

private def valPair (m n : ℕ) : (Fin m × Fin n) ↪ (ℕ × ℕ) :=
  ⟨fun c => (c.1.val, c.2.val), fun _ _ h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩

private def relationCells {m n : ℕ} (p : Fin m → Fin n → Prop) [DecidableRel p] :
    Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin m × Fin n)).filter (fun c => p c.1 c.2)).map (valPair m n)

private theorem mem_relationCells {m n i j : ℕ} (p : Fin m → Fin n → Prop) [DecidableRel p] :
    (i, j) ∈ relationCells p ↔
      ∃ hi : i < m, ∃ hj : j < n, p ⟨i, hi⟩ ⟨j, hj⟩ := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hm, he⟩ := Finset.mem_map.mp h
    have hrel := (Finset.mem_filter.mp hm).2
    change (a.val, b.val) = (i, j) at he
    cases he
    exact ⟨a.isLt, b.isLt, hrel⟩
  · rintro ⟨hi, hj, hp⟩
    exact Finset.mem_map.mpr ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

/-- A relation on two bounded axes gives a Young diagram if it is closed up and left. -/
private def diagramByRelation {m n : ℕ} (p : Fin m → Fin n → Prop) [DecidableRel p]
    (down : ∀ {i i' j j'}, i' ≤ i → j' ≤ j → p i j → p i' j') : YoungDiagram where
  cells := relationCells p
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hleft, hright⟩ h
    obtain ⟨hi, hj, hp⟩ := (mem_relationCells p).mp h
    exact (mem_relationCells p).mpr
      ⟨hleft.trans_lt hi, hright.trans_lt hj, down hleft hright hp⟩

private theorem mem_diagramByRelation {m n i j : ℕ} (p : Fin m → Fin n → Prop) [DecidableRel p]
    (down : ∀ {a a' b b'}, a' ≤ a → b' ≤ b → p a b → p a' b') :
    (i, j) ∈ diagramByRelation p down ↔
      ∃ hi : i < m, ∃ hj : j < n, p ⟨i, hi⟩ ⟨j, hj⟩ :=
  mem_relationCells p

private theorem pi_closed {g : ℕ} (X : Finset (Fin g))
    {i i' : Fin X.card} {j j' : Fin Xᶜ.card} (hi : i' ≤ i) (hj : j' ≤ j)
    (hp : position Xᶜ j < position X i.rev) :
    position Xᶜ j' < position X i'.rev :=
  ((position Xᶜ).monotone hj).trans_lt
    (hp.trans_le ((position X).monotone (Fin.rev_le_rev.mpr hi)))

private theorem tau_closed {g : ℕ} (X : Finset (Fin g))
    {i i' : Fin X.card} {j j' : Fin Xᶜ.card} (hi : i' ≤ i) (hj : j' ≤ j)
    (hp : position X i < position Xᶜ j.rev) :
    position X i' < position Xᶜ j'.rev :=
  ((position X).monotone hi).trans_lt
    (hp.trans_le ((position Xᶜ).monotone (Fin.rev_le_rev.mpr hj)))

/-- The partition `pi(X)`, with rows corresponding to selected positions
in descending order and columns to unselected positions in ascending order. -/
def pi {g : ℕ} (X : Finset (Fin g)) : YoungDiagram :=
  diagramByRelation (fun i j => position Xᶜ j < position X i.rev) (pi_closed X)

/-- Ressayre's rectangular partition `tau_g(X)`. Its rows are selected positions
in ascending order, and its columns unselected positions in descending order. -/
def tau {g : ℕ} (X : Finset (Fin g)) : YoungDiagram :=
  diagramByRelation (fun i j => position X i < position Xᶜ j.rev) (tau_closed X)

theorem mem_pi {g : ℕ} (X : Finset (Fin g)) {i j : ℕ} :
    (i, j) ∈ pi X ↔ ∃ hi : i < X.card, ∃ hj : j < Xᶜ.card,
      position Xᶜ ⟨j, hj⟩ < position X (Fin.rev ⟨i, hi⟩) :=
  by unfold pi; exact mem_relationCells _

theorem mem_tau {g : ℕ} (X : Finset (Fin g)) {i j : ℕ} :
    (i, j) ∈ tau X ↔ ∃ hi : i < X.card, ∃ hj : j < Xᶜ.card,
      position X ⟨i, hi⟩ < position Xᶜ (Fin.rev ⟨j, hj⟩) :=
  by unfold tau; exact mem_relationCells _

/-- Complementing the index set transposes the rectangular partition. -/
theorem pi_compl_eq_transpose_tau {g : ℕ} (X : Finset (Fin g)) :
    pi Xᶜ = (tau X).transpose := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_transpose]
  change (i, j) ∈ pi Xᶜ ↔ (j, i) ∈ tau X
  rw [mem_pi, mem_tau, exists_comm]
  exact Iff.of_eq (congrArg (fun Y : Finset (Fin g) =>
    ∃ hj : j < Y.card, ∃ hi : i < Xᶜ.card,
      position Y ⟨j, hj⟩ < position Xᶜ (Fin.rev ⟨i, hi⟩)) (compl_compl X))

private theorem rowLen_diagramByRelation {m n : ℕ} (p : Fin m → Fin n → Prop)
    [DecidableRel p] (down : ∀ {a a' b b'}, a' ≤ a → b' ≤ b → p a b → p a' b')
    (i : Fin m) :
    (diagramByRelation p down).rowLen i.val =
      ((Finset.univ : Finset (Fin n)).filter (p i)).card := by
  let emb : Fin n ↪ (ℕ × ℕ) :=
    ⟨fun j => (i.val, j.val), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩
  rw [YoungDiagram.rowLen_eq_card, ← Finset.card_map (f := emb)]
  congr 1
  ext ⟨a, b⟩
  constructor
  · intro h
    obtain ⟨hmem, hpos⟩ := YoungDiagram.mem_row_iff.mp h
    change a = i.val at hpos
    subst a
    obtain ⟨_, hb, hrel⟩ := (mem_diagramByRelation p down).mp hmem
    exact Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, rfl⟩
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp h
    change (i.val, j.val) = (a, b) at he
    cases he
    exact YoungDiagram.mem_row_iff.mpr
      ⟨(mem_diagramByRelation p down).mpr ⟨i.isLt, j.isLt, (Finset.mem_filter.mp hj).2⟩, rfl⟩

private theorem card_position_filter {g : ℕ} (X : Finset (Fin g)) (p : Fin g → Prop)
    [DecidablePred p] :
    ((Finset.univ : Finset (Fin X.card)).filter (fun i => p (position X i))).card =
      (X.filter p).card := by
  rw [← Finset.card_map (f := (position X).toEmbedding)]
  change (((Finset.univ : Finset (Fin X.card)).filter
    (p ∘ (position X).toEmbedding)).map (position X).toEmbedding).card = _
  rw [← Finset.filter_map, position, Finset.map_orderEmbOfFin_univ]

/-- The number of chosen positions strictly below the one with index `i` is `i`. -/
theorem card_filter_lt_position {g : ℕ} (X : Finset (Fin g)) (i : Fin X.card) :
    (X.filter (fun x => x < position X i)).card = i.val := by
  rw [← card_position_filter]
  have he : (Finset.univ.filter (fun j => position X j < position X i)) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact (position X).lt_iff_lt
  rw [he, Fin.card_Iio]

/-- The chosen and unchosen positions strictly below a selected one have
combined cardinality its zero-based position. -/
theorem card_compl_filter_lt_position_add {g : ℕ} (X : Finset (Fin g)) (i : Fin X.card) :
    (Xᶜ.filter (fun x => x < position X i)).card + i.val = (position X i).val := by
  let x := position X i
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Iio x) (fun y => y ∈ X)
  have hleft : (Finset.Iio x).filter (fun y => y ∈ X) = X.filter (fun y => y < x) := by
    ext y
    simp [and_comm]
  have hright : (Finset.Iio x).filter (fun y => y ∉ X) = Xᶜ.filter (fun y => y < x) := by
    ext y
    simp [and_comm]
  rw [hleft, hright, Fin.card_Iio] at h
  change (X.filter (fun y => y < position X i)).card +
    (Xᶜ.filter (fun y => y < position X i)).card = (position X i).val at h
  rw [card_filter_lt_position] at h
  omega

/-- Row `i` of `pi(X)` has length `x_b - b` in one-based
coordinates, with `b` taken in descending order. -/
theorem rowLen_pi {g : ℕ} (X : Finset (Fin g)) (i : Fin X.card) :
    (pi X).rowLen i.val = (position X i.rev).val - i.rev.val := by
  unfold pi
  rw [rowLen_diagramByRelation _ (pi_closed X) i,
    card_position_filter Xᶜ (fun y => y < position X i.rev)]
  have h := card_compl_filter_lt_position_add X i.rev
  omega

theorem rowLen_pi_eq_zero {g i : ℕ} (X : Finset (Fin g)) (hi : X.card ≤ i) :
    (pi X).rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨h, _, _⟩ := (mem_pi X).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
  omega

/-- The selected positions bound the height of their index diagram. -/
theorem pi_colLen_zero_le {g : ℕ} (X : Finset (Fin g)) :
    (pi X).colLen 0 ≤ X.card := by
  by_contra! h
  obtain ⟨hi, _, _⟩ := (mem_pi X).mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
  exact (Nat.lt_irrefl _ hi).elim

private theorem card_filter_rev {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin n)).filter (fun j => p j.rev)).card =
      (Finset.univ.filter p).card := by
  rw [← Finset.card_map (f := Fin.revPerm.toEmbedding)]
  change (((Finset.univ : Finset (Fin n)).filter
    (p ∘ Fin.revPerm.toEmbedding)).map Fin.revPerm.toEmbedding).card = _
  rw [← Finset.filter_map, Finset.map_univ_equiv]

/-- Ressayre's `g-s+b-x_b` formula, expressed in the zero-based coordinates
of `Fin g` and `Fin X.card`. -/
theorem rowLen_tau {g : ℕ} (X : Finset (Fin g)) (i : Fin X.card) :
    (tau X).rowLen i.val = g - X.card + i.val - (position X i).val := by
  unfold tau
  rw [rowLen_diagramByRelation _ (tau_closed X) i,
    card_filter_rev (fun j : Fin Xᶜ.card => position X i < position Xᶜ j),
    card_position_filter Xᶜ (fun y => position X i < y)]
  let x := position X i
  have he : Xᶜ.filter (fun y => ¬y < x) = Xᶜ.filter (fun y => x < y) := by
    apply Finset.filter_congr
    intro y hy
    have hne : x ≠ y := fun h => Finset.mem_compl.mp hy (h ▸ position_mem X i)
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hne, fun h => not_lt_of_ge h.le⟩
  have hp := Finset.card_filter_add_card_filter_not (s := Xᶜ) (fun y => y < x)
  rw [he] at hp
  have hbelow := card_compl_filter_lt_position_add X i
  change (Xᶜ.filter (fun y => y < x)).card + i.val = x.val at hbelow
  have htotal : Xᶜ.card = g - X.card := by rw [Finset.card_compl, Fintype.card_fin]
  change (Xᶜ.filter (fun y => x < y)).card = g - X.card + i.val - x.val
  omega

/-- Remove the diagram inside a rectangle and rotate the remaining cells by a half turn. -/
def rectangularComplement (rows cols : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  diagramByRelation (fun (i : Fin rows) (j : Fin cols) => (i.rev.val, j.rev.val) ∉ μ) (by
    intro i i' j j' hi hj hp hc
    exact hp (μ.up_left_mem (Fin.rev_le_rev.mpr hi) (Fin.rev_le_rev.mpr hj) hc))

theorem mem_rectangularComplement {rows cols i j : ℕ} (μ : YoungDiagram) :
    (i, j) ∈ rectangularComplement rows cols μ ↔
      ∃ hi : i < rows, ∃ hj : j < cols,
        ((Fin.rev ⟨i, hi⟩).val, (Fin.rev ⟨j, hj⟩).val) ∉ μ := by
  unfold rectangularComplement
  exact mem_relationCells _

theorem rowLen_rectangularComplement {rows : ℕ} (cols : ℕ) (μ : YoungDiagram) (i : Fin rows) :
    (rectangularComplement rows cols μ).rowLen i.val = cols - μ.rowLen i.rev.val := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_rectangularComplement]
  constructor
  · rintro ⟨_, hj, hnot⟩
    rw [YoungDiagram.mem_iff_lt_rowLen] at hnot
    simp only [Fin.val_rev] at hnot ⊢
    omega
  · intro h
    refine ⟨i.isLt, by omega, ?_⟩
    rw [YoungDiagram.mem_iff_lt_rowLen]
    simp only [Fin.val_rev] at h ⊢
    omega

theorem rowLen_rectangularComplement_eq_zero {rows cols i : ℕ} (μ : YoungDiagram)
    (hi : rows ≤ i) : (rectangularComplement rows cols μ).rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨h, _, _⟩ := (mem_rectangularComplement μ).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
  omega

theorem transpose_rectangularComplement (rows cols : ℕ) (μ : YoungDiagram) :
    (rectangularComplement rows cols μ).transpose =
      rectangularComplement cols rows μ.transpose := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_transpose]
  change (j, i) ∈ rectangularComplement rows cols μ ↔ (i, j) ∈ _
  simp only [mem_rectangularComplement, YoungDiagram.mem_transpose, Prod.swap]
  constructor
  · rintro ⟨hj, hi, h⟩
    exact ⟨hi, hj, h⟩
  · rintro ⟨hi, hj, h⟩
    exact ⟨hj, hi, h⟩

/-- Ressayre's diagram is the rectangular complement of the index-set partition. -/
theorem tau_eq_rectangularComplement_pi {g : ℕ} (X : Finset (Fin g)) :
    tau X = rectangularComplement X.card Xᶜ.card (pi X) := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [mem_tau, mem_rectangularComplement]
  constructor
  · rintro ⟨hi, hj, hlt⟩
    refine ⟨hi, hj, ?_⟩
    intro hmem
    obtain ⟨_, _, hgt⟩ := (mem_pi X).mp hmem
    change position Xᶜ (Fin.rev ⟨j, hj⟩) < position X (Fin.rev (Fin.rev ⟨i, hi⟩)) at hgt
    rw [Fin.rev_rev] at hgt
    exact (not_lt_of_gt hlt) hgt
  · rintro ⟨hi, hj, hnot⟩
    refine ⟨hi, hj, lt_of_le_of_ne (le_of_not_gt ?_) ?_⟩
    · intro hgt
      apply hnot
      refine (mem_pi X).mpr ⟨(Fin.rev ⟨i, hi⟩).isLt, (Fin.rev ⟨j, hj⟩).isLt, ?_⟩
      change position Xᶜ (Fin.rev ⟨j, hj⟩) < position X (Fin.rev (Fin.rev ⟨i, hi⟩))
      rwa [Fin.rev_rev]
    · intro he
      exact Finset.mem_compl.mp (position_mem Xᶜ _) (he ▸ position_mem X _)

/-- The diagram of a complementary index set is the rectangular complement of the
transposed diagram of the index set. -/
theorem pi_compl_eq_rectangularComplement_transpose {g : ℕ} (X : Finset (Fin g)) :
    pi Xᶜ = rectangularComplement Xᶜ.card X.card (pi X).transpose := by
  rw [pi_compl_eq_transpose_tau, tau_eq_rectangularComplement_pi, transpose_rectangularComplement]

end QtSelection.LR.Horn
