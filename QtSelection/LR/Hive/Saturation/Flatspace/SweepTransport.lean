import QtSelection.LR.Hive.Saturation.Flatspace.PathTransport
import QtSelection.LR.Hive.Saturation.Flatspace.SideNeighbors
import QtSelection.LR.Hive.Saturation.Flatspace.SideOrientation

/-!
# Sweeping through the maximum length sides of a hive

The side transport takes continuations inside triangles and parallelograms,
and crosses every marked side into the adjacent patch. Ranking these
crossings gives a mark set in each visited patch with the required local
corner and nonconsecutiveness conditions.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

private abbrev SweepSide (h : Hive n ℝ) (d : MotionDirection) (m : ℕ) :=
  {p : AffinePatch h.val × Fin 6 // (p.1.polygon h.rhombusConcave).sideLengths p.2 = m ∧
    SideLengths.Transverse d.code p.2}

namespace SweepSide

variable {h : Hive n ℝ} {d : MotionDirection} {m : ℕ}

private abbrev patch (s : SweepSide h d m) : AffinePatch h.val := s.val.1
private abbrev index (s : SweepSide h d m) : Fin 6 := s.val.2

private theorem long (hm : 2 ≤ m) (s : SweepSide h d m) :
    2 ≤ (s.patch.polygon h.rhombusConcave).sideLengths s.index := by
  rw [s.property.1]
  exact hm

private theorem transverse_opposite (s : SweepSide h d m) :
    SideLengths.Transverse d.code (s.index + 3) := by
  rw [SideLengths.Transverse, SideLengths.enters_opposite_iff_leaves, SideLengths.leaves_opposite_iff_enters]
  exact s.property.2.symm

private noncomputable def cross (hReg : RegularBoundary (boundary h)) (hm : 2 ≤ m)
    (s : SweepSide h d m) : SweepSide h d m := by
  let hOpp := AffinePatch.exists_oppositeSide_of_two_le h hReg s.patch s.index (s.long hm)
  exact ⟨(hOpp.choose, s.index + 3), hOpp.choose_spec.length_eq.trans s.property.1, s.transverse_opposite⟩

private theorem cross_neighbor (hReg : RegularBoundary (boundary h)) (hm : 2 ≤ m)
    (s : SweepSide h d m) : AffinePatch.OppositeSide h.rhombusConcave s.patch s.index
      (s.cross hReg hm).patch :=
  (AffinePatch.exists_oppositeSide_of_two_le h hReg s.patch s.index (s.long hm)).choose_spec

private theorem cross_involutive (hReg : RegularBoundary (boundary h)) (hm : 2 ≤ m) :
    Function.Involutive (cross (d := d) hReg hm) := by
  intro s
  let t := s.cross hReg hm
  apply Subtype.ext
  refine Prod.ext ?_ (SideLengths.opposite_involution s.index)
  exact AffinePatch.oppositeSide_unique (s.cross_neighbor hReg hm).symm (t.cross_neighbor hReg hm)
    (lt_of_lt_of_le (by decide) (t.long hm))

private noncomputable abbrev rank (s : SweepSide h d m) : ℤ :=
  d.sideLevel (s.patch.polygon h.rhombusConcave) s.index

private theorem rank_cross (hReg : RegularBoundary (boundary h)) (hm : 2 ≤ m) (s : SweepSide h d m) :
    (s.cross hReg hm).rank = s.rank := by
  have hs := s.cross_neighbor hReg hm
  change d.sideLevel ((s.cross hReg hm).patch.polygon h.rhombusConcave) (s.index + 3) = _
  simp only [MotionDirection.sideLevel, hs.first_eq, hs.last_eq]
  exact add_comm _ _

private noncomputable abbrev chosenMate (s : SweepSide h d m) : Option (Fin 6) :=
  (s.patch.polygon h.rhombusConcave).sideLengths.sweepMate d.code s.index

private theorem mate_spec (hm : 2 ≤ m) {s : SweepSide h d m} {k : Fin 6}
    (hk : s.chosenMate = some k) :
    (s.patch.polygon h.rhombusConcave).sideLengths k = m ∧
      SideLengths.OppositeCrossing d.code s.index k ∧ k ≠ s.index ∧
      k ≠ s.index + 1 ∧ s.index ≠ k + 1 := by
  have hPos := lt_of_lt_of_le (by decide : 0 < 2) (s.long hm)
  have hC := (s.patch.polygon h.rhombusConcave).sideLengths_closed (s.patch.polygon_tight h.rhombusConcave)
  obtain ⟨hLen, hCross, hNe⟩ := SideLengths.sweepMate_spec hC hPos s.property.2 hk
  exact ⟨hLen.trans s.property.1, hCross, hNe⟩

private noncomputable def makeMate (hm : 2 ≤ m) {s : SweepSide h d m} {k : Fin 6}
    (hk : s.chosenMate = some k) : SweepSide h d m := by
  have hSpec := mate_spec hm hk
  exact ⟨(s.patch, k), hSpec.1, hSpec.2.1.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)⟩

private noncomputable def mate (hm : 2 ≤ m) (s : SweepSide h d m) : Option (SweepSide h d m) := by
  classical
  exact if hk : ∃ k, s.chosenMate = some k then some (makeMate hm hk.choose_spec) else none

private theorem mate_eq_some_iff (hm : 2 ≤ m) {s t : SweepSide h d m} :
    s.mate hm = some t ↔ s.patch = t.patch ∧ s.chosenMate = some t.index := by
  classical
  unfold mate
  split_ifs with hk
  · constructor
    · intro he
      obtain rfl := Option.some.inj he.symm
      exact ⟨rfl, hk.choose_spec⟩
    · rintro ⟨hp, hi⟩
      exact congrArg some (Subtype.ext (Prod.ext hp (Option.some.inj (hk.choose_spec.symm.trans hi))))
  · constructor
    · intro he
      contradiction
    · rintro ⟨_, he⟩
      exact (hk ⟨t.index, he⟩).elim

private theorem mate_reciprocal (hm : 2 ≤ m) {s t : SweepSide h d m} (hk : s.mate hm = some t) :
    t.mate hm = some s := by
  obtain ⟨hp, hi⟩ := (mate_eq_some_iff hm).mp hk
  refine (mate_eq_some_iff hm).mpr ⟨hp.symm, ?_⟩
  have hR := SideLengths.sweepMate_reverse s.property.2 hi
  simpa only [chosenMate, hp] using hR

private theorem not_entering_of_leaving {k : Fin 6} (hL : d.leaving k) : ¬ d.entering k := by
  intro hE
  exact SideLengths.not_enters_and_leaves d.code k
    ⟨(d.enters_code_iff k).mpr hE, (d.leaves_code_iff k).mpr hL⟩

private theorem leaving_of_not_entering (s : SweepSide h d m) (hE : ¬ d.entering s.index) :
    d.leaving s.index := by
  have hT := s.property.2
  simp only [SideLengths.Transverse, d.enters_code_iff, d.leaves_code_iff] at hT
  exact hT.resolve_left hE

private theorem mate_enter (hm : 2 ≤ m) {s t : SweepSide h d m} (hk : s.mate hm = some t) :
    d.entering t.index ↔ ¬ d.entering s.index := by
  have hC := (mate_spec hm ((mate_eq_some_iff hm).mp hk).2).2.1
  simp only [SideLengths.OppositeCrossing, d.enters_code_iff, d.leaves_code_iff] at hC
  rcases hC with ⟨hE, hL⟩ | ⟨hL, hE⟩
  · exact iff_of_false (not_entering_of_leaving hL) (not_not_intro hE)
  · exact iff_of_true hE (not_entering_of_leaving hL)

private noncomputable def transport (hReg : RegularBoundary (boundary h)) (hm : 2 ≤ m) :
    SideTransport (SweepSide h d m) (AffinePatch h.val) ℤ where
  patch := patch
  enter s := d.entering s.index
  rank := rank
  cross := cross hReg hm
  cross_involutive := cross_involutive hReg hm
  cross_enter s := by
    change d.entering (s.index + 3) ↔ ¬ d.entering s.index
    rw [d.entering_opposite_iff_leaving]
    exact ⟨not_entering_of_leaving, s.leaving_of_not_entering⟩
  rank_cross := rank_cross hReg hm
  mate := mate hm
  mate_reciprocal := mate_reciprocal hm
  mate_patch h := ((mate_eq_some_iff hm).mp h).1
  mate_enter := mate_enter hm
  rank_separates {s t} hp he hl := by
    obtain ⟨hJ, hI, hD⟩ := s.patch.polygon_widths_pos h.rhombusConcave
    have hS := lt_of_lt_of_le (by decide : 0 < 2) (s.long hm)
    have hT := lt_of_lt_of_le (by decide : 0 < 2) (t.long hm)
    change d.sideLevel (s.patch.polygon h.rhombusConcave) s.index <
      d.sideLevel (t.patch.polygon h.rhombusConcave) t.index
    rw [← hp] at hT ⊢
    exact d.sideLevel_lt _ (s.patch.polygon_tight h.rhombusConcave) hJ hI hD he
      (t.leaving_of_not_entering hl) hS hT

end SweepSide

/-- Every globally longest side of length at least two belongs to a family
of mutually paired marks which covers the sharp corners of every visited
patch and has no two consecutive marks on any patch. -/
theorem exists_sweep_marks (h : Hive n ℝ) (hReg : RegularBoundary (boundary h))
    {m : ℕ} (hm : 2 ≤ m)
    (hMax : ∀ (a : AffinePatch h.val) k, (a.polygon h.rhombusConcave).sideLengths k ≤ m)
    {a₀ : AffinePatch h.val} {k₀ : Fin 6} (hStart : (a₀.polygon h.rhombusConcave).sideLengths k₀ = m) :
    ∃ M : AffinePatch h.val → Finset (Fin 6), k₀ ∈ M a₀ ∧
      (∀ a k, k ∈ M a → (a.polygon h.rhombusConcave).sideLengths k = m) ∧
      (∀ a k, k ∈ M a → k + 1 ∉ M a) ∧
      (∀ a, (M a).Nonempty → SideLengths.Covers (a.polygon h.rhombusConcave).sideLengths (M a)) ∧
      (∀ a k, k ∈ M a → ∃ b, AffinePatch.OppositeSide h.rhombusConcave a k b ∧ k + 3 ∈ M b) := by
  classical
  obtain ⟨d, hd⟩ := MotionDirection.exists_entering_or_leaving k₀
  have hd' : SideLengths.Transverse d.code k₀ := by
    simpa only [SideLengths.Transverse, d.enters_code_iff, d.leaves_code_iff] using hd
  let seed : SweepSide h d m := ⟨(a₀, k₀), hStart, hd'⟩
  let T := SweepSide.transport (d := d) hReg hm
  let M (a : AffinePatch h.val) : Finset (Fin 6) := Finset.univ.filter fun k ↦
    ∃ s : SweepSide h d m, s.patch = a ∧ s.index = k ∧ T.Marked seed s
  have hMem (a : AffinePatch h.val) (k : Fin 6) : k ∈ M a ↔
      ∃ s : SweepSide h d m, s.patch = a ∧ s.index = k ∧ T.Marked seed s := by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
  have hInitial : k₀ ∈ M a₀ := (hMem a₀ k₀).mpr ⟨seed, rfl, rfl, T.marked_seed seed⟩
  refine ⟨M, hInitial, ?_, ?_, ?_, ?_⟩
  · intro a k hk
    obtain ⟨s, hs, hi, _⟩ := (hMem a k).mp hk
    simpa only [hs, hi] using s.property.1
  · intro a k hk hl
    obtain ⟨s, hS, hK, hs⟩ := (hMem a k).mp hk
    obtain ⟨t, hT, hL, ht⟩ := (hMem a (k + 1)).mp hl
    have hSame : T.patch s = T.patch t := hS.trans hT.symm
    have hPair : t = s ∨ T.mate s = some t := (T.marked_iff_eq_or_mate_of_same_patch hs hSame).mp ht
    rcases hPair with he | he
    · have hEq : k + 1 = k := hL.symm.trans ((congrArg SweepSide.index he).trans hK)
      exact (show ∀ x : Fin 6, x + 1 ≠ x by decide) k hEq
    · change s.mate hm = some t at he
      have hMate := ((SweepSide.mate_eq_some_iff hm).mp he).2
      exact (SweepSide.mate_spec hm hMate).2.2.2.1 (hL.trans (congrArg (· + 1) hK.symm))
  · intro a ha k hk
    obtain ⟨l, hl⟩ := ha
    obtain ⟨s, hS, _, hs⟩ := (hMem a l).mp hl
    let w := (s.patch.polygon h.rhombusConcave).sideLengths
    have hW : w.Closed := (s.patch.polygon h.rhombusConcave).sideLengths_closed
      (s.patch.polygon_tight h.rhombusConcave)
    have hK : w k = 0 := by
      change (s.patch.polygon h.rhombusConcave).sideLengths k = 0
      rwa [hS]
    have hPos := lt_of_lt_of_le (by decide : 0 < 2) (s.long hm)
    obtain ⟨j, hj, _, hAdj⟩ := SideLengths.exists_marked_cover (d := d.code) (k := s.index) hW hPos
      (fun k ↦ (hMax s.patch k).trans_eq s.property.1.symm) hK
    have hJ : j ∈ M a := by
      rcases SideLengths.mem_markedSides_iff.mp hj with hIndex | hMate
      · exact (hMem a j).mpr ⟨s, hS, hIndex.symm, hs⟩
      · let t := SweepSide.makeMate hm hMate
        have he : T.mate s = some t := (SweepSide.mate_eq_some_iff hm).mpr ⟨rfl, hMate⟩
        exact (hMem a j).mpr ⟨t, hS, rfl, (T.marked_iff_of_mate seed he).mp hs⟩
    rcases hAdj with rfl | rfl
    · exact Or.inl hJ
    · exact Or.inr hJ
  · intro a k hk
    obtain ⟨s, hS, hK, hs⟩ := (hMem a k).mp hk
    let t := s.cross hReg hm
    have hOpp : AffinePatch.OppositeSide h.rhombusConcave a k t.patch := by
      simpa only [hS, hK] using s.cross_neighbor hReg hm
    have hT : T.Marked seed t := (T.marked_cross_iff seed s).mpr hs
    exact ⟨t.patch, hOpp, (hMem _ _).mpr ⟨t, rfl, congrArg (· + 3) hK, hT⟩⟩

end QtSelection.LR.Hive.Saturation
