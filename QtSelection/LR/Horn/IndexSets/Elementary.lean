import QtSelection.LR.Horn.IndexSets.Blocks
import QtSelection.LR.Schur

/-!
# Elementary Horn index sets

Empty and full index sets give the empty diagram. A singleton gives a row,
and the complement of a singleton gives a column. These index sets supply the
interlacing inequalities in the two-block cone.
-/

namespace QtSelection.LR.Horn

@[simp] theorem pi_empty {g : ℕ} : pi (∅ : Finset (Fin g)) = ⊥ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp [mem_pi]

@[simp] theorem pi_univ {g : ℕ} : pi (Finset.univ : Finset (Fin g)) = ⊥ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp [mem_pi]

/-- The row associated to a singleton has length given by its zero-based position. -/
theorem rowLen_pi_singleton {g : ℕ} (i : Fin g) (a : ℕ) :
    (pi ({i} : Finset (Fin g))).rowLen a = if a = 0 then i.val else 0 := by
  split_ifs with ha
  · subst a
    let k : Fin ({i} : Finset (Fin g)).card := ⟨0, by simp⟩
    have hpos : position {i} k.rev = i := by
      simpa using position_mem {i} k.rev
    have hk : k.rev.val = 0 := by simp [Fin.val_rev, k]
    change (pi ({i} : Finset (Fin g))).rowLen k.val = _
    rw [rowLen_pi, hpos, hk, Nat.sub_zero]
  · exact rowLen_pi_eq_zero _ (by
      rw [Finset.card_singleton]
      omega)

theorem pi_singleton_eq_of_val_eq {g h : ℕ} {i : Fin g} {j : Fin h}
    (hval : i.val = j.val) : pi ({i} : Finset (Fin g)) = pi ({j} : Finset (Fin h)) := by
  apply YoungDiagram.rowLen_injective
  funext a
  rw [rowLen_pi_singleton, rowLen_pi_singleton, hval]

/-- The `tau` row of a singleton counts positions after the chosen position. -/
theorem rowLen_tau_singleton {g : ℕ} (i : Fin g) (a : ℕ) :
    (tau ({i} : Finset (Fin g))).rowLen a = if a = 0 then g - 1 - i.val else 0 := by
  split_ifs with ha
  · subst a
    let k : Fin ({i} : Finset (Fin g)).card := ⟨0, by simp⟩
    have hpos : position {i} k = i := by
      simpa using position_mem {i} k
    change (tau ({i} : Finset (Fin g))).rowLen k.val = _
    rw [rowLen_tau, hpos]
    simp [k]
  · apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨hlt, _, _⟩ := (mem_tau {i}).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
    simp only [Finset.card_singleton] at hlt
    omega

/-- The column of a complemented singleton depends only on the number of positions after it. -/
theorem pi_compl_singleton_eq_of_coheight_eq {g h : ℕ} {i : Fin g} {j : Fin h}
    (hval : g - 1 - i.val = h - 1 - j.val) :
    pi ({i} : Finset (Fin g))ᶜ = pi ({j} : Finset (Fin h))ᶜ := by
  rw [pi_compl_eq_transpose_tau, pi_compl_eq_transpose_tau]
  congr 1
  apply YoungDiagram.rowLen_injective
  funext a
  rw [rowLen_tau_singleton, rowLen_tau_singleton, hval]

theorem mem_iff_exists_position {g : ℕ} (X : Finset (Fin g)) (i : Fin g) :
    i ∈ X ↔ ∃ j : Fin X.card, position X j = i := by
  have hmap : Finset.univ.map (position X).toEmbedding = X :=
    Finset.map_orderEmbOfFin_univ X rfl
  conv_lhs => rw [← hmap]
  simp

/-- Rewriting the ambient size along an equality preserves the index diagram. -/
theorem pi_map_castOrderIso {g h : ℕ} (heq : g = h) (X : Finset (Fin g)) :
    pi (X.map (Fin.castOrderIso heq).toEmbedding) = pi X := by
  subst h
  simp

/-- Fixing the number of selected positions makes the assignment `pi` injective. -/
theorem eq_of_pi_eq_of_card_eq {g : ℕ} {X Y : Finset (Fin g)}
    (hpi : pi X = pi Y) (hcard : X.card = Y.card) : X = Y := by
  have hpos (i : Fin X.card) : position X i = position Y (Fin.cast hcard i) := by
    have hleft := rowLen_pi X i.rev
    have hright := rowLen_pi Y (Fin.cast hcard i).rev
    have hrev : i.rev.val = (Fin.cast hcard i).rev.val := by simp [Fin.val_rev, hcard]
    rw [hpi, hrev, Fin.rev_rev] at hleft
    rw [Fin.rev_rev] at hright
    have hX := card_compl_filter_lt_position_add X i
    have hY := card_compl_filter_lt_position_add Y (Fin.cast hcard i)
    simp only [Fin.val_cast] at hright hY
    apply Fin.ext
    omega
  ext k
  rw [mem_iff_exists_position, mem_iff_exists_position]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.cast hcard i, (hpos i).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨Fin.cast hcard.symm j, ?_⟩
    simpa using hpos (Fin.cast hcard.symm j)

end QtSelection.LR.Horn

namespace QtSelection.LR

open scoped Classical in
/-- The empty diagram is a left unit for the Littlewood–Richardson coefficients. -/
theorem coefficient_bot_left (mu nu : YoungDiagram) :
    coefficient ⊥ mu nu = if nu = mu then 1 else 0 :=
  TauCeti.natCard_lrTableau_bot_left nu mu

open scoped Classical in
/-- The empty diagram is a right unit for the Littlewood–Richardson coefficients. -/
theorem coefficient_bot_right (lam nu : YoungDiagram) :
    coefficient lam ⊥ nu = if nu = lam then 1 else 0 :=
  TauCeti.natCard_lrTableau_bot_right lam nu

end QtSelection.LR
