import QtSelection.LR.Hive.Fulton.BadRhombus
import QtSelection.LR.Hive.Fulton.Chord
import QtSelection.LR.Hive.Fulton.PreservingCycle

/-!
# Local feasibility of a chord splice at a bad rhombus

A candidate splice introduces one new directed rise on the short chord
and keeps the two perimeter rises at one endpoint. Any new negative
contribution must use the chord. The two adjacent rim vertices have the
same new label as the high endpoint, so the new contribution is never
acute. An obtuse contribution identifies exactly a tight adjacent radial
rhombus with a straight crossing of the old variation.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

private abbrev shared₁ (r : RhombusIndex n) := (rhombusSharedVertices r).1
private abbrev shared₂ (r : RhombusIndex n) := (rhombusSharedVertices r).2
private abbrev acute₁ (r : RhombusIndex n) := (rhombusOppositeVertices r).1
private abbrev acute₂ (r : RhombusIndex n) := (rhombusOppositeVertices r).2

/-- For a candidate chord splice `w`, every new rise encountered in a
rhombus turn is in the old support or is the directed chord `p` to `q`.
All tested pairs are actual lattice edges, including the short diagonal. -/
def ShortcutSupport (v w : Vertex n → ℤ) (p q : Vertex n) : Prop :=
  ∀ (r : RhombusIndex n) a b,
    (a = shared₁ r ∨ a = shared₂ r) →
    ((b = shared₁ r ∨ b = shared₂ r) ∨ (b = acute₁ r ∨ b = acute₂ r)) →
    w a < w b → v a < v b ∨ a = p ∧ b = q

/-- One of the two straight crossings that can block a shortcut through
radial edge `k` at the center of `H`. -/
def UnitHexagon.ShortcutBlocker (H : UnitHexagon n) (f v : Vertex n → ℤ) (k : Fin 6) : Prop :=
  (intRhombusSlack (H.radial (k + 1)) f = 0 ∧ v (H.rim (k + 2)) = v H.center + 1) ∨
  (intRhombusSlack (H.radial (k - 1)) f = 0 ∧ v (H.rim (k - 2)) = v H.center + 1)

private theorem pred_pred (k : Fin 6) : k - 1 - 1 = k - 2 := by fin_cases k <;> decide
private theorem add_two_ne_self (k : Fin 6) : k + 2 ≠ k := by fin_cases k <;> decide
private theorem sub_two_ne_self (k : Fin 6) : k - 2 ≠ k := by fin_cases k <;> decide

private theorem radial_eq_if_both_shared (H : UnitHexagon n) (k : Fin 6) {r : RhombusIndex n}
    (hne : H.center ≠ H.rim k) (hc : H.center = shared₁ r ∨ H.center = shared₂ r)
    (hq : H.rim k = shared₁ r ∨ H.rim k = shared₂ r) : r = H.radial k := by
  obtain ⟨l, rfl⟩ := H.exists_radial_of_shared r (hc.imp Eq.symm Eq.symm)
  rcases H.radial_shared_vertices l with hl | hl
  · rw [show shared₁ (H.radial l) = H.center from congrArg Prod.fst hl,
      show shared₂ (H.radial l) = H.rim l from congrArg Prod.snd hl] at hq
    exact congrArg H.radial (H.rim_injective (hq.resolve_left hne.symm)).symm
  · rw [show shared₁ (H.radial l) = H.rim l from congrArg Prod.fst hl,
      show shared₂ (H.radial l) = H.center from congrArg Prod.snd hl] at hq
    exact congrArg H.radial (H.rim_injective (hq.resolve_right hne.symm)).symm

private theorem radial_eq_if_shared_acute (H : UnitHexagon n) (k : Fin 6) {r : RhombusIndex n}
    (hc : H.center = shared₁ r ∨ H.center = shared₂ r)
    (hq : H.rim k = acute₁ r ∨ H.rim k = acute₂ r) :
    r = H.radial (k + 1) ∨ r = H.radial (k - 1) := by
  obtain ⟨l, rfl⟩ := H.exists_radial_of_shared r (hc.imp Eq.symm Eq.symm)
  have hDir : k = l - 1 ∨ k = l + 1 := by
    rcases H.radial_opposite_vertices l with he | he
    · rw [show acute₁ (H.radial l) = H.rim (l - 1) from congrArg Prod.fst he,
        show acute₂ (H.radial l) = H.rim (l + 1) from congrArg Prod.snd he] at hq
      exact hq.imp (fun h ↦ H.rim_injective h) (fun h ↦ H.rim_injective h)
    · rw [show acute₁ (H.radial l) = H.rim (l + 1) from congrArg Prod.fst he,
        show acute₂ (H.radial l) = H.rim (l - 1) from congrArg Prod.snd he] at hq
      exact hq.symm.imp (fun h ↦ H.rim_injective h) (fun h ↦ H.rim_injective h)
  rcases hDir with h | h
  · left
    rw [h, sub_add_cancel _ (1 : Fin 6)]
  · right
    rw [h, add_sub_cancel_right _ (1 : Fin 6)]

private theorem rim_mem_shared (H : UnitHexagon n) (k : Fin 6) :
    H.rim k = shared₁ (H.radial k) ∨ H.rim k = shared₂ (H.radial k) := by
  rcases H.radial_shared_vertices k with h | h
  · exact Or.inr (congrArg Prod.snd h).symm
  · exact Or.inl (congrArg Prod.fst h).symm

private theorem rim_succ_mem_acute (H : UnitHexagon n) (k : Fin 6) :
    H.rim (k + 1) = acute₁ (H.radial k) ∨ H.rim (k + 1) = acute₂ (H.radial k) := by
  rcases H.radial_opposite_vertices k with h | h
  · exact Or.inr (congrArg Prod.snd h).symm
  · exact Or.inl (congrArg Prod.fst h).symm

private theorem rim_pred_mem_acute (H : UnitHexagon n) (k : Fin 6) :
    H.rim (k - 1) = acute₁ (H.radial k) ∨ H.rim (k - 1) = acute₂ (H.radial k) := by
  rcases H.radial_opposite_vertices k with h | h
  · exact Or.inl (congrArg Prod.fst h).symm
  · exact Or.inr (congrArg Prod.snd h).symm

/-- A chord splice preserves every tight rhombus unless one of the two
explicit straight blockers occurs at the endpoint whose perimeter rises
the splice retains. -/
theorem UnitHexagon.shortcut_preserves_tight_of_no_blocker (H : UnitHexagon n)
    {f v w : Vertex n → ℤ} (k : Fin 6) (hBad : BadRhombus f v (H.radial k))
    (hBinaryV : (∀ p, v p = 0 ∨ v p = 1) ∨ (∀ p, v p = 0 ∨ v p = -1))
    (hBinaryW : (∀ p, w p = 0 ∨ w p = 1) ∨ (∀ p, w p = 0 ∨ w p = -1))
    (hPreserve : ∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r v)
    (hSupport : ShortcutSupport v w H.center (H.rim k))
    (hChord : w H.center < w (H.rim k))
    (hKeep₁ : w H.center < w (H.rim (k - 1))) (hKeep₂ : w H.center < w (H.rim (k + 1)))
    (hNoBlock : ¬ H.ShortcutBlocker f v k) :
    ∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r w := by
  have hSpanV (p q : Vertex n) : v p - v q ≤ 1 := by
    rcases hBinaryV with hb | hb <;> have hp := hb p <;> have hq := hb q <;> omega
  have hSpanW (p q : Vertex n) : w p - w q ≤ 1 := by
    rcases hBinaryW with hb | hb <;> have hp := hb p <;> have hq := hb q <;> omega
  have hEq₁ : w (H.rim (k - 1)) = w (H.rim k) := by
    have hBound₁ := hSpanW (H.rim (k - 1)) H.center
    have hBound₂ := hSpanW (H.rim k) H.center
    omega
  have hEq₂ : w (H.rim (k + 1)) = w (H.rim k) := by
    have hBound₁ := hSpanW (H.rim (k + 1)) H.center
    have hBound₂ := hSpanW (H.rim k) H.center
    omega
  have hCenterNe : H.center ≠ H.rim k := fun he ↦ hChord.ne (congrArg w he)
  intro r hr
  by_contra hn
  obtain ⟨c, hc⟩ := (intRhombusSlack_lt_zero_iff_of_binary r hBinaryW).mp (lt_of_not_ge hn)
  have hOld (c : RhombusCorner) (hc : c.negativeSupported v r) : False :=
    (not_lt_of_ge (hPreserve r hr)) ((intRhombusSlack_lt_zero_iff_of_binary r hBinaryV).mpr ⟨c, hc⟩)
  have hAcute (a : Vertex n) (ha : a = acute₁ r ∨ a = acute₂ r)
      (hLow₁ : w (shared₁ r) < w a) (hLow₂ : w (shared₂ r) < w a) :
      v (shared₁ r) < v a ∧ v (shared₂ r) < v a := by
    have hNoChord (p : Vertex n) (hp : p = shared₁ r ∨ p = shared₂ r) :
        ¬ (p = H.center ∧ a = H.rim k) := by
      rintro ⟨hP, hA⟩
      have hCenter : H.center = shared₁ r ∨ H.center = shared₂ r := by simpa only [hP] using hp
      have hHead : H.rim k = acute₁ r ∨ H.rim k = acute₂ r := by simpa only [hA] using ha
      have hLow (z : Vertex n) (hz : z = shared₁ r ∨ z = shared₂ r) : w z < w (H.rim k) := by
        rcases hz with rfl | rfl
        · rwa [← hA]
        · rwa [← hA]
      rcases radial_eq_if_shared_acute H k hCenter hHead with hR | hR
      · rw [hR] at hLow
        exact (hLow _ (rim_mem_shared H (k + 1))).ne hEq₂
      · rw [hR] at hLow
        exact (hLow _ (rim_mem_shared H (k - 1))).ne hEq₁
    exact ⟨(hSupport r _ _ (Or.inl rfl) (Or.inr ha) hLow₁).resolve_right (hNoChord _ (Or.inl rfl)),
      (hSupport r _ _ (Or.inr rfl) (Or.inr ha) hLow₂).resolve_right (hNoChord _ (Or.inr rfl))⟩
  have hObtuse (a : Vertex n) (ha : a = shared₁ r ∨ a = shared₂ r)
      (hLow₁ : w a < w (acute₁ r)) (hLow₂ : w a < w (acute₂ r))
      (b : Vertex n) (hb : (b = shared₁ r ∨ b = shared₂ r) ∨ (b = acute₁ r ∨ b = acute₂ r))
      (hLow : w a < w b) : v a < v b := by
    apply (hSupport r a b ha hb hLow).resolve_right
    rintro ⟨hA, hB⟩
    have hCenter : H.center = shared₁ r ∨ H.center = shared₂ r := by simpa only [hA] using ha
    have hHead : ((H.rim k = shared₁ r ∨ H.rim k = shared₂ r) ∨
        (H.rim k = acute₁ r ∨ H.rim k = acute₂ r)) := by simpa only [hB] using hb
    rcases hHead with hS | hO
    · have he := radial_eq_if_both_shared H k hCenterNe hCenter hS
      rw [he, hBad.1] at hr
      exact one_ne_zero hr
    · apply hNoBlock
      have hRise (z : Vertex n) (hz : z = acute₁ r ∨ z = acute₂ r) (hne : z ≠ H.rim k) :
          v z = v H.center + 1 := by
        have hw : w a < w z := by rcases hz with rfl | rfl <;> assumption
        have hv := (hSupport r a z ha (Or.inr hz) hw).resolve_right (fun hc ↦ hne hc.2)
        rw [hA] at hv
        have hBound := hSpanV z H.center
        omega
      rcases radial_eq_if_shared_acute H k hCenter hO with hR | hR
      · left
        refine ⟨hR ▸ hr, hRise _ ?_ (fun he ↦ add_two_ne_self k (H.rim_injective he))⟩
        rw [hR, ← radial_succ_succ]
        exact rim_succ_mem_acute H (k + 1)
      · right
        refine ⟨hR ▸ hr, hRise _ ?_ (fun he ↦ sub_two_ne_self k (H.rim_injective he))⟩
        rw [hR, ← pred_pred]
        exact rim_pred_mem_acute H (k - 1)
  cases c with
  | downAcute =>
    have hw : w (shared₁ r) < w (acute₂ r) ∧ w (shared₂ r) < w (acute₂ r) := by
      simpa [RhombusCorner.negativeSupported, rhombusPerimeter, sub_pos, sub_neg] using hc
    apply hOld .downAcute
    simpa [RhombusCorner.negativeSupported, rhombusPerimeter, sub_pos, sub_neg] using
      hAcute _ (Or.inr rfl) hw.1 hw.2
  | upAcute =>
    have hw : w (shared₂ r) < w (acute₁ r) ∧ w (shared₁ r) < w (acute₁ r) := by
      simpa [RhombusCorner.negativeSupported, rhombusPerimeter, sub_pos, sub_neg] using hc
    have hv := hAcute _ (Or.inl rfl) hw.2 hw.1
    apply hOld .upAcute
    simpa [RhombusCorner.negativeSupported, rhombusPerimeter, sub_pos, sub_neg] using And.symm hv
  | firstObtuse =>
    have hw : w (shared₁ r) < w (acute₂ r) ∧ w (shared₁ r) < w (acute₁ r) ∧
        w (shared₁ r) < w (shared₂ r) := by
      simpa [RhombusCorner.negativeSupported, rhombusPerimeter, rhombusDiagonal, sub_pos, sub_neg] using hc
    have hv := hObtuse _ (Or.inl rfl) hw.2.1 hw.1
    apply hOld .firstObtuse
    simpa [RhombusCorner.negativeSupported, rhombusPerimeter, rhombusDiagonal, sub_pos, sub_neg] using
      And.intro (hv _ (Or.inr (Or.inr rfl)) hw.1)
        (And.intro (hv _ (Or.inr (Or.inl rfl)) hw.2.1) (hv _ (Or.inl (Or.inr rfl)) hw.2.2))
  | secondObtuse =>
    have hw : w (shared₂ r) < w (acute₁ r) ∧ w (shared₂ r) < w (acute₂ r) ∧
        w (shared₂ r) < w (shared₁ r) := by
      simpa [RhombusCorner.negativeSupported, rhombusPerimeter, rhombusDiagonal, sub_pos, sub_neg] using hc
    have hv := hObtuse _ (Or.inr rfl) hw.1 hw.2.1
    apply hOld .secondObtuse
    simpa [RhombusCorner.negativeSupported, rhombusPerimeter, rhombusDiagonal, sub_pos, sub_neg] using
      And.intro (hv _ (Or.inr (Or.inl rfl)) hw.1)
        (And.intro (hv _ (Or.inr (Or.inr rfl)) hw.2.1) (hv _ (Or.inl (Or.inl rfl)) hw.2.2))

private def edgeEnds : GridEdge n → Vertex n × Vertex n
  | .vertical ⟨⟨j, i⟩, hij⟩ => by
    have h : (j : ℕ) ≤ i := hij
    exact (Vertex.chart n j i h i.isLt.le, Vertex.chart n j (i + 1) (by omega) i.isLt)
  | .horizontal ⟨⟨j, i⟩, hij⟩ => by
    have h : (j : ℕ) ≤ i := hij
    exact (Vertex.chart n j (i + 1) (by omega) i.isLt,
      Vertex.chart n (j + 1) (i + 1) (by omega) i.isLt)
  | .diagonal ⟨⟨j, i⟩, hij⟩ => by
    have h : (j : ℕ) ≤ i := hij
    exact (Vertex.chart n (j + 1) (i + 1) (by omega) i.isLt,
      Vertex.chart n j i h i.isLt.le)

private theorem signedLabel_eq_edgeEnds {A : Type*} [AddCommGroup A]
    (f : Vertex n → A) (e : GridEdge n) : e.signedLabel f = f (edgeEnds e).2 - f (edgeEnds e).1 := by
  rcases e with (⟨⟨j, i⟩, hij⟩ | ⟨⟨j, i⟩, hij⟩ | ⟨⟨j, i⟩, hij⟩) <;> rfl

private theorem edgeEnds_down_horizontal (t : Cone.UpperWindow n) :
    edgeEnds (triangleSide (.inr t) .horizontal) =
      (Vertex.chart n t.val.1 t.val.2 t.property.le t.val.2.isLt.le,
        Vertex.chart n (t.val.1 + 1) t.val.2 t.property t.val.2.isLt.le) := by
  rcases t with ⟨⟨j, i⟩, h⟩
  have hj : (j : ℕ) < i := h
  have hi : (i : ℕ) - 1 + 1 = i := by omega
  apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext <;> apply Fin.ext <;> first | rfl | exact hi

private theorem shortEdge_ends (r : RhombusIndex n) :
    edgeEnds (GridEdge.ofRhombus r) = (shared₁ r, shared₂ r) ∨
      edgeEnds (GridEdge.ofRhombus r) = (shared₂ r, shared₁ r) := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem exists_edge_of_shared_corner_pair (r : RhombusIndex n) {a b : Vertex n}
    (ha : a = shared₁ r ∨ a = shared₂ r)
    (hb : (b = shared₁ r ∨ b = shared₂ r) ∨ (b = acute₁ r ∨ b = acute₂ r)) (hne : a ≠ b) :
    ∃ e : GridEdge n, edgeEnds e = (a, b) ∨ edgeEnds e = (b, a) := by
  let up := (rhombusTriangles r).1
  let down := (rhombusTriangles r).2
  rcases ha with rfl | rfl <;> rcases hb with (rfl | rfl) | (rfl | rfl)
  all_goals try
    first
    | exact (hne rfl).elim
    | exact ⟨GridEdge.ofRhombus r, shortEdge_ends r⟩
    | exact ⟨GridEdge.ofRhombus r, (shortEdge_ends r).symm⟩
  all_goals
    rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hin⟩))
  all_goals first
  | exact ⟨triangleSide up .vertical, Or.inl rfl⟩
  | exact ⟨triangleSide up .vertical, Or.inr rfl⟩
  | exact ⟨triangleSide up .horizontal, Or.inl rfl⟩
  | exact ⟨triangleSide up .horizontal, Or.inr rfl⟩
  | exact ⟨triangleSide up .diagonal, Or.inl rfl⟩
  | exact ⟨triangleSide up .diagonal, Or.inr rfl⟩
  | exact ⟨triangleSide down .vertical, Or.inl rfl⟩
  | exact ⟨triangleSide down .vertical, Or.inr rfl⟩
  | exact ⟨triangleSide down .diagonal, Or.inl rfl⟩
  | exact ⟨triangleSide down .diagonal, Or.inr rfl⟩
  | exact ⟨triangleSide down .horizontal, Or.inl (edgeEnds_down_horizontal _)⟩
  | exact ⟨triangleSide down .horizontal, Or.inr (edgeEnds_down_horizontal _)⟩

/-- A trace that keeps only old signed edges away from the new chord has
the comparison property required by the local shortcut proof. -/
theorem UnitHexagon.shortcutSupport_of_signed_restriction (H : UnitHexagon n) (k : Fin 6)
    {v w : Vertex n → ℤ}
    (hRestrict : ∀ e : GridEdge n, e ≠ GridEdge.ofRhombus (H.radial k) →
      e.signedLabel w = 0 ∨ e.signedLabel w = e.signedLabel v)
    (hChord : w H.center < w (H.rim k)) : ShortcutSupport v w H.center (H.rim k) := by
  have hEndsChord : edgeEnds (GridEdge.ofRhombus (H.radial k)) = (H.center, H.rim k) ∨
      edgeEnds (GridEdge.ofRhombus (H.radial k)) = (H.rim k, H.center) := by
    have h := shortEdge_ends (H.radial k)
    rcases H.radial_shared_vertices k with he | he
    · rw [show shared₁ (H.radial k) = H.center from congrArg Prod.fst he,
        show shared₂ (H.radial k) = H.rim k from congrArg Prod.snd he] at h
      exact h
    · rw [show shared₁ (H.radial k) = H.rim k from congrArg Prod.fst he,
        show shared₂ (H.radial k) = H.center from congrArg Prod.snd he] at h
      exact h.symm
  intro r a b ha hb hRise
  have hNe : a ≠ b := fun he ↦ hRise.ne (congrArg w he)
  obtain ⟨e, hEnds | hEnds⟩ := exists_edge_of_shared_corner_pair r ha hb hNe
  · by_cases he : e = GridEdge.ofRhombus (H.radial k)
    · right
      have hPair := hEndsChord
      rw [← he, hEnds] at hPair
      rcases hPair with hPair | hPair
      · exact Prod.mk.inj hPair
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
        exact (not_lt_of_ge hChord.le hRise).elim
    · left
      rcases hRestrict e he with h | h
      · rw [signedLabel_eq_edgeEnds w e, hEnds] at h
        exact (hRise.ne (sub_eq_zero.mp h).symm).elim
      · rw [signedLabel_eq_edgeEnds w e, signedLabel_eq_edgeEnds v e, hEnds] at h
        change w b - w a = v b - v a at h
        omega
  · by_cases he : e = GridEdge.ofRhombus (H.radial k)
    · right
      have hPair := hEndsChord
      rw [← he, hEnds] at hPair
      rcases hPair with hPair | hPair
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
        exact (not_lt_of_ge hChord.le hRise).elim
      · exact (Prod.mk.inj hPair).symm
    · left
      rcases hRestrict e he with h | h
      · rw [signedLabel_eq_edgeEnds w e, hEnds] at h
        exact (hRise.ne (sub_eq_zero.mp h)).elim
      · rw [signedLabel_eq_edgeEnds w e, signedLabel_eq_edgeEnds v e, hEnds] at h
        change w a - w b = v a - v b at h
        omega

private theorem UnitHexagon.shortcut_keeps_adjacent_rises (H : UnitHexagon n) (k : Fin 6)
    {v w : Vertex n → ℤ}
    (hRestrict : ∀ e : GridEdge n, e ≠ GridEdge.ofRhombus (H.radial k) →
      e.signedLabel w = 0 ∨ e.signedLabel w = e.signedLabel v)
    (hEq : v H.center = v (H.rim k))
    (hHigh₁ : v (H.rim (k - 1)) = v H.center + 1)
    (hHigh₂ : v (H.rim (k + 1)) = v H.center + 1)
    (hChord : w H.center < w (H.rim k)) :
    w H.center < w (H.rim (k - 1)) ∧ w H.center < w (H.rim (k + 1)) := by
  have keep (l : Fin 6) (hl : l ≠ k) (hAcute : H.rim l = acute₁ (H.radial k) ∨ H.rim l = acute₂ (H.radial k))
      (hHigh : v (H.rim l) = v H.center + 1) : w H.center < w (H.rim l) := by
    have hVert : H.rim k ≠ H.rim l := fun he ↦ hl (H.rim_injective he.symm)
    let d := GridEdge.ofRhombus (H.radial k)
    have hEndsChord : edgeEnds d = (H.center, H.rim k) ∨ edgeEnds d = (H.rim k, H.center) := by
      rcases H.radial_shared_vertices k with he | he
      · exact (shortEdge_ends (H.radial k)).imp
          (fun h ↦ h.trans he) (fun h ↦ h.trans (congrArg Prod.swap he))
      · exact (shortEdge_ends (H.radial k)).symm.imp
          (fun h ↦ h.trans (congrArg Prod.swap he)) (fun h ↦ h.trans he)
    have hLC : H.rim l ≠ H.center := by
      intro he
      rw [he] at hHigh
      omega
    obtain ⟨e, he | he⟩ := exists_edge_of_shared_corner_pair (H.radial k)
      (rim_mem_shared H k) (Or.inr hAcute) hVert
    · have hne : e ≠ d := by
        intro eq
        rw [← eq, he] at hEndsChord
        rcases hEndsChord with h | h
        · exact hVert (congrArg Prod.snd h).symm
        · exact hLC (congrArg Prod.snd h)
      have hh := hRestrict e hne
      rw [signedLabel_eq_edgeEnds w e, signedLabel_eq_edgeEnds v e, he] at hh
      change w (H.rim l) - w (H.rim k) = 0 ∨
        w (H.rim l) - w (H.rim k) = v (H.rim l) - v (H.rim k) at hh
      omega
    · have hne : e ≠ d := by
        intro eq
        rw [← eq, he] at hEndsChord
        rcases hEndsChord with h | h
        · exact hLC (congrArg Prod.fst h)
        · exact hVert (congrArg Prod.fst h).symm
      have hh := hRestrict e hne
      rw [signedLabel_eq_edgeEnds w e, signedLabel_eq_edgeEnds v e, he] at hh
      change w (H.rim k) - w (H.rim l) = 0 ∨
        w (H.rim k) - w (H.rim l) = v (H.rim k) - v (H.rim l) at hh
      omega
  have hPred : k - 1 ≠ k := by fin_cases k <;> decide
  have hSucc : k + 1 ≠ k := by fin_cases k <;> decide
  exact ⟨keep _ hPred (rim_pred_mem_acute H k) hHigh₁, keep _ hSucc (rim_succ_mem_acute H k) hHigh₂⟩

private theorem cycleSideAssignment_zero_iff {a : TurnVertex n} (c : (turnGraph n).Walk a a)
    (hc : c.IsCycle) (e : GridEdge n) : cycleSideAssignment c e = 0 ↔ (.inl e : TurnVertex n) ∉ c.support := by
  constructor
  · intro h hp
    have hd : (.inl e : TurnVertex n) ∈ c.darts.map (·.fst) := by
      by_cases ha : (.inl e : TurnVertex n) = a
      · exact List.mem_map.mpr ⟨c.firstDart hc.not_nil, c.firstDart_mem_darts _, ha.symm⟩
      · rw [Walk.map_fst_darts]
        rw [← c.dropLast_support_concat, List.mem_append] at hp
        exact hp.resolve_right (by simpa)
    obtain ⟨d, hd, he⟩ := List.mem_map.mp hd
    have hOne := (dart_mem_iff_walkFlow_eq_one hc.isTrail d).mp hd
    rw [he] at hOne
    rcases hTarget : d.snd with e' | t
    · exact (fullTrianglePorts n).not_adj_sides e e' (by simpa only [he, hTarget] using d.adj)
    · have hFlow := (fullTrianglePorts n).flow_side_port_eq
        (F := walkFlow (1 : ℤ) c) (fun _ _ ↦ walkFlow_eq_zero_of_not_adj 1 c)
        (fun u ↦ by rw [sum_neighbor_walkFlow, sub_self]) e t
      change _ = (if _ then cycleSideAssignment c e else 0) -
        (if _ then cycleSideAssignment c e else 0) at hFlow
      rw [h] at hFlow
      rw [hTarget] at hOne
      simp at hFlow
      omega
  · intro h
    apply walkFlow_eq_zero_of_not_mem_edges
    exact fun he ↦ h (c.fst_mem_support_of_mem_edges he)

private theorem sideAssignment_restriction_of_darts {a b : TurnVertex n}
    {c : (turnGraph n).Walk a a} {q : (turnGraph n).Walk b b}
    (hc : c.IsCycle) (hq : q.IsCycle) {e : GridEdge n}
    (hDarts : ∀ d ∈ q.darts, d.fst = .inl e ∨ d.snd = .inl e → d ∈ c.darts) :
    cycleSideAssignment q e = 0 ∨ cycleSideAssignment q e = cycleSideAssignment c e := by
  let u : TurnVertex n := .inl e
  let t : TurnVertex n := .inr ((fullTrianglePorts n).up e)
  change walkFlow 1 q u t = 0 ∨ walkFlow 1 q u t = walkFlow 1 c u t
  rcases walkFlow_unit_cases hq.isTrail u t with h | ⟨h, d, hd, ha, hb⟩ | ⟨h, d, hd, ha, hb⟩
  · exact Or.inl h
  · right
    have hOld := (dart_mem_iff_walkFlow_eq_one hc.isTrail d).mp (hDarts d hd (Or.inl ha))
    rw [ha, hb] at hOld
    exact h.trans hOld.symm
  · right
    have hOld := (dart_mem_iff_walkFlow_eq_one hc.isTrail d).mp (hDarts d hd (Or.inr hb))
    rw [ha, hb, walkFlow_reverse_pair] at hOld
    omega

private theorem shortUpAdj (r : RhombusIndex n) :
    (turnGraph n).Adj (.inr (rhombusTriangles r).1) (.inl (GridEdge.ofRhombus r)) :=
  ((turnGraph_adj_iff _ _).mpr (shortEdge_mem_triangleSides r).1).symm

private theorem shortDownAdj (r : RhombusIndex n) :
    (turnGraph n).Adj (.inl (GridEdge.ofRhombus r)) (.inr (rhombusTriangles r).2) :=
  (turnGraph_adj_iff _ _).mpr (shortEdge_mem_triangleSides r).2

/-- Split a native cycle at an unused rhombus short edge. The two shorter
cycles use opposite signs on this edge and retain the old signed assignment
on every traversed edge away from the chord. -/
theorem exists_shorter_cycle_with_signed_chord {a : TurnVertex n} (c : (turnGraph n).Walk a a)
    (hc : c.IsCycle) (r : RhombusIndex n) (hUp : .inr (rhombusTriangles r).1 ∈ c.support)
    (hDown : .inr (rhombusTriangles r).2 ∈ c.support)
    (hMissing : cycleSideAssignment c (GridEdge.ofRhombus r) = 0) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    ∃ b : TurnVertex n, ∃ q : (turnGraph n).Walk b b, q.IsCycle ∧ q.length < c.length ∧
      cycleSideAssignment q (GridEdge.ofRhombus r) = z ∧
      ∀ e : GridEdge n, e ≠ GridEdge.ofRhombus r →
        cycleSideAssignment q e = 0 ∨ cycleSideAssignment q e = cycleSideAssignment c e := by
  let x : TurnVertex n := .inr (rhombusTriangles r).1
  let y : TurnVertex n := .inr (rhombusTriangles r).2
  let m : TurnVertex n := .inl (GridEdge.ofRhombus r)
  have hxy : x ≠ y := by
    obtain ⟨u, hu⟩ := rhombusTriangles_has_up r
    obtain ⟨v, hv⟩ := rhombusTriangles_has_down r
    simp [x, y, hu, hv]
  have hNot : ¬ (turnGraph n).Adj x y := (fullTrianglePorts n).not_adj_ports _ _
  have hUnique : ∀ u, (turnGraph n).Adj x u → (turnGraph n).Adj u y → u = m := by
    rintro (e | t) ha hb
    · exact congrArg Sum.inl (sharedEdge_eq_ofRhombus r e
        ((turnGraph_adj_iff _ _).mp ha.symm) ((turnGraph_adj_iff _ _).mp hb))
    · exact ((fullTrianglePorts n).not_adj_ports _ _ ha).elim
  obtain ⟨p, q, hp, hq, hP, hQ, ht⟩ := split_cycle_at_unused_middle c hc hUp hDown hxy hNot
    (shortUpAdj r) (shortDownAdj r) hUnique ((cycleSideAssignment_zero_iff c hc _).mp hMissing)
  let pc := (p.cons (shortUpAdj r).symm).cons (shortDownAdj r).symm
  let qc := (q.cons (shortDownAdj r)).cons (shortUpAdj r)
  have hDartP : ∀ d ∈ pc.darts, d.fst = .inl (GridEdge.ofRhombus r) ∧ d.snd = x ∨
      d.fst = y ∧ d.snd = .inl (GridEdge.ofRhombus r) ∨ d ∈ c.darts := by
    intro d hd
    simp only [pc, Walk.darts_cons, List.mem_cons] at hd
    rcases hd with h | h | h
    · right; left; subst d; exact ⟨rfl, rfl⟩
    · left; subst d; exact ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (ht.mem_iff.mp (by simp [h])))
  have hDartQ : ∀ d ∈ qc.darts, d.fst = x ∧ d.snd = .inl (GridEdge.ofRhombus r) ∨
      d.fst = .inl (GridEdge.ofRhombus r) ∧ d.snd = y ∨ d ∈ c.darts := by
    intro d hd
    simp only [qc, Walk.darts_cons, List.mem_cons] at hd
    rcases hd with h | h | h
    · left; subst d; exact ⟨rfl, rfl⟩
    · right; left; subst d; exact ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (ht.mem_iff.mp (by simp [h])))
  have hSigP : cycleSideAssignment pc (GridEdge.ofRhombus r) = 1 := by
    change walkFlow 1 pc m (.inr ((fullTrianglePorts n).up (GridEdge.ofRhombus r))) = 1
    rw [show (fullTrianglePorts n).up (GridEdge.ofRhombus r) = (rhombusTriangles r).1 from
      GridEdge.upTriangle_ofRhombus r]
    exact (dart_mem_iff_walkFlow_eq_one hp.isTrail ⟨(m, x), (shortUpAdj r).symm⟩).mp (by simp [m, x])
  have hSigQ : cycleSideAssignment qc (GridEdge.ofRhombus r) = -1 := by
    change walkFlow 1 qc m (.inr ((fullTrianglePorts n).up (GridEdge.ofRhombus r))) = -1
    rw [show (fullTrianglePorts n).up (GridEdge.ofRhombus r) = (rhombusTriangles r).1 from
      GridEdge.upTriangle_ofRhombus r]
    have hOne := (dart_mem_iff_walkFlow_eq_one hq.isTrail ⟨(x, m), shortUpAdj r⟩).mp (by simp [m, x])
    change walkFlow 1 qc x m = 1 at hOne
    rw [walkFlow_reverse_pair] at hOne
    change walkFlow 1 qc m x = -1
    omega
  rcases hz with rfl | rfl
  · refine ⟨y, pc, hp, hP, hSigP, fun e he ↦ sideAssignment_restriction_of_darts hc hp ?_⟩
    intro d hd hEither
    rcases hDartP d hd with h | h | h
    · rcases hEither with h' | h'
      · exact (he (Sum.inl.inj (h'.symm.trans h.1))).elim
      · exact False.elim (Sum.inr_ne_inl (show x = .inl e from h.2.symm.trans h'))
    · rcases hEither with h' | h'
      · exact False.elim (Sum.inr_ne_inl (show y = .inl e from h.1.symm.trans h'))
      · exact (he (Sum.inl.inj (h'.symm.trans h.2))).elim
    · exact h
  · refine ⟨x, qc, hq, hQ, hSigQ, fun e he ↦ sideAssignment_restriction_of_darts hc hq ?_⟩
    intro d hd hEither
    rcases hDartQ d hd with h | h | h
    · rcases hEither with h' | h'
      · exact False.elim (Sum.inr_ne_inl (show x = .inl e from h.1.symm.trans h'))
      · exact (he (Sum.inl.inj (h'.symm.trans h.2))).elim
    · rcases hEither with h' | h'
      · exact (he (Sum.inl.inj (h'.symm.trans h.1))).elim
      · exact False.elim (Sum.inr_ne_inl (show y = .inl e from h.2.symm.trans h'))
    · exact h

private theorem span_of_binary {v : Vertex n → ℤ}
    (h : (∀ p, v p = 0 ∨ v p = 1) ∨ (∀ p, v p = 0 ∨ v p = -1)) (p q : Vertex n) :
    v p - v q ≤ 1 := by
  rcases h with h | h <;> have hp := h p <;> have hq := h q <;> omega

/-- Each endpoint of the short edge of a bad rhombus on a shortest
flat-preserving cycle has one of the two straight blockers. -/
theorem UnitHexagon.shortcutBlocker_of_shortest_flat_preserving (H : UnitHexagon n)
    {f : Vertex n → ℤ} {a : TurnVertex n} (c : (turnGraph n).Walk a a) (hc : c.IsCycle)
    (hPreserve : ∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r (cyclePotential c))
    (hMin : ∀ (b : TurnVertex n) (q : (turnGraph n).Walk b b), q.IsCycle →
      (∀ r, intRhombusSlack r f = 0 → 0 ≤ intRhombusSlack r (cyclePotential q)) → c.length ≤ q.length)
    (k : Fin 6) (hBad : BadRhombus f (cyclePotential c) (H.radial k)) :
    H.ShortcutBlocker f (cyclePotential c) k := by
  classical
  let r := H.radial k
  let v := cyclePotential c
  have hBinary := cyclePotential_binary c hc
  obtain ⟨hDownTurn, hUpTurn⟩ := (intRhombusSlack_cyclePotential_eq_neg_two_iff hc r).mp hBad.2
  have support (t : DirectedTurn n) (h : t.OccursCyclically c hc.not_nil) : .inr t.triangle ∈ c.support := by
    have hFlow := ((occursCyclically_iff_turn_flow hc t).mp h).1
    exact c.dart_snd_mem_support_of_mem_darts ((dart_mem_iff_walkFlow_eq_one hc.isTrail t.entryDart).mpr hFlow)
  have hCorners := corners_of_slack_neg_two (span_of_binary hBinary) hBad.2
  have hEnds : edgeEnds (GridEdge.ofRhombus r) = (H.center, H.rim k) ∨
      edgeEnds (GridEdge.ofRhombus r) = (H.rim k, H.center) := by
    have h := shortEdge_ends r
    rcases H.radial_shared_vertices k with he | he
    · exact h.imp (fun he' ↦ he'.trans he) (fun he' ↦ he'.trans (congrArg Prod.swap he))
    · exact h.symm.imp (fun he' ↦ he'.trans (congrArg Prod.swap he)) (fun he' ↦ he'.trans he)
  have hEq : v H.center = v (H.rim k) := by
    rcases H.radial_shared_vertices k with he | he
    · exact (congrArg v (congrArg Prod.fst he)).symm.trans (hCorners.1.trans (congrArg v (congrArg Prod.snd he)))
    · exact (congrArg v (congrArg Prod.snd he)).symm.trans (hCorners.1.symm.trans (congrArg v (congrArg Prod.fst he)))
  have hHigh₁ : v (H.rim (k - 1)) = v H.center + 1 := by
    have hLoss := hBad.2
    change intRhombusSlack (H.radial k) v = -2 at hLoss
    rw [H.int_radial_slack] at hLoss
    have h₁ := span_of_binary hBinary (H.rim (k - 1)) H.center
    have h₂ := span_of_binary hBinary (H.rim (k + 1)) H.center
    change v (H.rim (k - 1)) - v H.center ≤ 1 at h₁
    change v (H.rim (k + 1)) - v H.center ≤ 1 at h₂
    omega
  have hHigh₂ : v (H.rim (k + 1)) = v H.center + 1 := by
    have hLoss := hBad.2
    change intRhombusSlack (H.radial k) v = -2 at hLoss
    rw [H.int_radial_slack] at hLoss
    omega
  have hMissing : cycleSideAssignment c (GridEdge.ofRhombus r) = 0 := by
    rw [← signedLabel_cyclePotential, signedLabel_eq_edgeEnds]
    change v _ - v _ = 0
    obtain he | he := hEnds <;> simp [he, hEq]
  have hShortcut : ∃ (b : TurnVertex n) (q : (turnGraph n).Walk b b),
      q.IsCycle ∧ q.length < c.length ∧ cyclePotential q H.center < cyclePotential q (H.rim k) ∧
      ∀ e : GridEdge n, e ≠ GridEdge.ofRhombus r →
        e.signedLabel (cyclePotential q) = 0 ∨ e.signedLabel (cyclePotential q) = e.signedLabel v := by
    rcases hEnds with he | he
    · obtain ⟨b, q, hq, hShort, hDiff, hRestrict⟩ :=
        exists_shorter_cycle_with_signed_chord c hc r (support _ hUpTurn) (support _ hDownTurn)
          hMissing 1 (Or.inl rfl)
      rw [← signedLabel_cyclePotential, signedLabel_eq_edgeEnds (cyclePotential q), he] at hDiff
      exact ⟨b, q, hq, hShort, by change cyclePotential q (H.rim k) - cyclePotential q H.center = 1 at hDiff; omega,
        fun e hne ↦ by simpa only [v, signedLabel_cyclePotential] using hRestrict e hne⟩
    · obtain ⟨b, q, hq, hShort, hDiff, hRestrict⟩ :=
        exists_shorter_cycle_with_signed_chord c hc r (support _ hUpTurn) (support _ hDownTurn)
          hMissing (-1) (Or.inr rfl)
      rw [← signedLabel_cyclePotential, signedLabel_eq_edgeEnds (cyclePotential q), he] at hDiff
      exact ⟨b, q, hq, hShort, by change cyclePotential q H.center - cyclePotential q (H.rim k) = -1 at hDiff; omega,
        fun e hne ↦ by simpa only [v, signedLabel_cyclePotential] using hRestrict e hne⟩
  obtain ⟨b, q, hq, hShort, hChord, hRestrict⟩ := hShortcut
  by_contra hNot
  have hKeep := H.shortcut_keeps_adjacent_rises k hRestrict hEq hHigh₁ hHigh₂ hChord
  have hPres := H.shortcut_preserves_tight_of_no_blocker k hBad hBinary (cyclePotential_binary q hq)
    hPreserve (H.shortcutSupport_of_signed_restriction k hRestrict hChord) hChord hKeep.1 hKeep.2 hNot
  exact (not_lt_of_ge (hMin b q hq hPres)) hShort

/-- A shortest cycle that preserves tight rhombi makes a valid unit
integer step. The two-endpoint propagation of bad diagonals contradicts
the acyclicity of their primal graph. -/
theorem exists_second_integerHive_of_shortest_flat_preserving_cycle {b : HiveBoundary n ℤ}
    (h : Fibre b) {a : TurnVertex n} (c : (turnGraph n).Walk a a) (hc : c.IsCycle)
    (hPreserve : ∀ r, intRhombusSlack r h.val.val = 0 → 0 ≤ intRhombusSlack r (cyclePotential c))
    (hMin : ∀ (a' : TurnVertex n) (q : (turnGraph n).Walk a' a'), q.IsCycle →
      (∀ r, intRhombusSlack r h.val.val = 0 → 0 ≤ intRhombusSlack r (cyclePotential q)) → c.length ≤ q.length) :
    ∃ g : Fibre b, g ≠ h := by
  have hSpan := span_of_binary (cyclePotential_binary c hc)
  apply exists_second_integerHive_of_bad_extension h (cycleSideAssignment c)
    (cycleSideAssignment_boundary c) (cycleSideAssignment_closed c) (cycleSideAssignment_nonzero c hc)
    (cycleSideAssignment_unit c hc) (cycleSideAssignment_support_minimal c hc) hSpan hPreserve
  dsimp only
  intro p q he
  change (shortEdgeGraph (BadRhombus h.val.val (cyclePotential c))).Adj p q at he
  have hNe : p ≠ q := he.ne
  change ∃ r : RhombusIndex n, BadRhombus h.val.val (cyclePotential c) r ∧
    (((rhombusSharedVertices r).1 = p ∧ (rhombusSharedVertices r).2 = q) ∨
      ((rhombusSharedVertices r).2 = p ∧ (rhombusSharedVertices r).1 = q)) at he
  obtain ⟨r, hBad, hEnds⟩ := he
  have hInterior := interior_shared_of_slack_neg_two hSpan (cyclePotential_zeroBorder c) hBad.2
  have hp : IsInterior p := by
    rcases hEnds with ⟨he, _⟩ | ⟨he, _⟩
    · exact he ▸ hInterior.1
    · exact he ▸ hInterior.2
  obtain ⟨H, hCenter⟩ := UnitHexagon.exists_center_of_isInterior hp
  have hShared : (rhombusSharedVertices r).1 = H.center ∨ (rhombusSharedVertices r).2 = H.center := by
    rcases hEnds with ⟨he, _⟩ | ⟨he, _⟩
    · exact Or.inl (he.trans hCenter.symm)
    · exact Or.inr (he.trans hCenter.symm)
  obtain ⟨k, rfl⟩ := H.exists_radial_of_shared r hShared
  have hRim : H.rim k = q := by
    rcases H.radial_shared_vertices k with he' | he' <;> rw [he'] at hEnds
    · rcases hEnds with ⟨_, hR⟩ | ⟨hR, hC⟩
      · exact hR
      · exact (hNe (hCenter.symm.trans hC)).elim
    · rcases hEnds with ⟨hR, hC⟩ | ⟨_, hR⟩
      · exact (hNe (hCenter.symm.trans hC)).elim
      · exact hR
  have hBlocker := H.shortcutBlocker_of_shortest_flat_preserving c hc hPreserve hMin k hBad
  obtain ⟨z, hz, hne⟩ := H.bad_edge_continues_of_straight_blocker h.val.rhombusConcave hSpan hPreserve k hBad hBlocker
  exact ⟨z, hCenter ▸ hz, hRim ▸ hne⟩

/-- The existence of any simple cycle preserving all tight rhombi implies
the existence of a second integer hive with the same boundary. -/
theorem exists_second_integerHive_of_flat_preserving_cycle {b : HiveBoundary n ℤ} (h : Fibre b)
    (hExists : ∃ (a : TurnVertex n) (p : (turnGraph n).Walk a a), p.IsCycle ∧
      ∀ r, rhombusSlack r (fun x ↦ (h.val.val x : ℝ)) = 0 → 0 ≤ intRhombusSlack r (cyclePotential p)) :
    ∃ g : Fibre b, g ≠ h := by
  obtain ⟨a, p, hp, hKeep, hMin⟩ := exists_shortest_flat_preserving_cycle hExists
  have hCast (r : RhombusIndex n) :
      rhombusSlack r (fun x ↦ (h.val.val x : ℝ)) = 0 ↔ intRhombusSlack r h.val.val = 0 := by
    rw [← cast_intRhombusSlack, Int.cast_eq_zero]
  exact exists_second_integerHive_of_shortest_flat_preserving_cycle h p hp
    (fun r hr ↦ hKeep r ((hCast r).mpr hr))
    (fun a' q hq hPres ↦ hMin a' q hq (fun r hr ↦ hPres r ((hCast r).mp hr)))

end QtSelection.LR.Hive.Fulton
