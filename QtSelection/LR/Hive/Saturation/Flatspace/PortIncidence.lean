import QtSelection.LR.Hive.Saturation.Flatspace.SmallTiles

/-!
# Incidences in the reduced flatspace graph

The nonisolated triangle ports have exactly their three triangle sides.
The nonisolated rhombus channels have exactly the two opposite sides in
their direction. These are the incidence statements needed for both parts
of the forest argument.
-/

open scoped Classical

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ} {f : Vertex n → ℝ}

theorem tilePort_eq_center_iff {t u : UnitTriangle n} {d : EdgeOrientation} :
    tilePort f t d = .inl u ↔ t = u ∧ SingletonTile f t := by
  classical
  by_cases h : SingletonTile f t
  · rw [tilePort_eq_center _ h]
    simp [h]
  · unfold SingletonTile at h
    have hE := not_not.mp h
    unfold tilePort
    rw [dite_eq_left hE]
    simp [SingletonTile, hE]

theorem tilePort_eq_channel_iff (hSmall : SmallTiles f) {t : UnitTriangle n}
    {d c : EdgeOrientation} {r : RhombusIndex n} :
    tilePort f t d = .inr (r, c) ↔
      rhombusSlack r f = 0 ∧ IncidentRhombus t r ∧ d = c := by
  classical
  constructor
  · intro he
    by_cases h : SingletonTile f t
    · rw [tilePort_eq_center _ h] at he
      contradiction
    · obtain ⟨s, hs, ht⟩ := not_not.mp h
      rw [tilePort_eq_channel hSmall _ hs ht] at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
      exact ⟨hs, ht, rfl⟩
  · rintro ⟨hr, ht, rfl⟩
    exact tilePort_eq_channel hSmall _ hr ht

/-- The side of a singleton triangular tile with the given orientation. -/
def singletonSide {t : UnitTriangle n} (ht : SingletonTile f t) (d : EdgeOrientation) :
    RetainedEdge f := ⟨triangleSide t d, retained_of_singletonTile ht (triangleSide_mem_triangleSides t d)⟩

theorem singletonSide_injective {t : UnitTriangle n} (ht : SingletonTile f t) :
    Function.Injective (singletonSide ht) := by
  intro d c h
  have hd := congrArg (fun e : RetainedEdge f ↦ e.val.orientation) h
  simpa [singletonSide] using hd

/-- The side of a rhombus channel in the up triangle. -/
def channelUpSide (hSmall : SmallTiles f) {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) (d : EdgeOrientation)
    (hd : d ≠ (GridEdge.ofRhombus r).orientation) : RetainedEdge f :=
  ⟨triangleSide (rhombusTriangles r).1 d,
    retained_of_on_channel hSmall hr (Or.inl rfl) (triangleSide_mem_triangleSides _ _) (by simpa)⟩

/-- The opposite side of the same channel, in the down triangle. -/
def channelDownSide (hSmall : SmallTiles f) {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) (d : EdgeOrientation)
    (hd : d ≠ (GridEdge.ofRhombus r).orientation) : RetainedEdge f :=
  ⟨triangleSide (rhombusTriangles r).2 d,
    retained_of_on_channel hSmall hr (Or.inr rfl) (triangleSide_mem_triangleSides _ _) (by simpa)⟩

theorem channelUpSide_ne_channelDownSide (hSmall : SmallTiles f) {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) (d : EdgeOrientation)
    (hd : d ≠ (GridEdge.ofRhombus r).orientation) :
    channelUpSide hSmall hr d hd ≠ channelDownSide hSmall hr d hd := by
  intro he
  exact hd ((triangleSide_eq_iff_short_orientation r d).mp (congrArg Subtype.val he))

theorem upTilePort_eq_channel_iff (hSmall : SmallTiles f) {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) (d : EdgeOrientation)
    (hd : d ≠ (GridEdge.ofRhombus r).orientation) (e : RetainedEdge f) :
    upTilePort e = .inr (r, d) ↔ e = channelUpSide hSmall hr d hd := by
  rw [upTilePort, tilePort_eq_channel_iff hSmall]
  constructor
  · rintro ⟨_, ht, ho⟩
    apply Subtype.ext
    change e.val = triangleSide (rhombusTriangles r).1 d
    have h := left_eq_of_incident_up ht
    rw [h, ← ho]
    exact (triangleSide_eq_of_mem_triangleSides ((mem_triangleSides_up_iff _ _).mpr rfl)).symm
  · rintro rfl
    let e := channelUpSide hSmall hr d hd
    have he : e.val ∈ triangleSides (rhombusTriangles r).1 := triangleSide_mem_triangleSides _ _
    obtain ⟨p, hp⟩ := rhombusTriangles_has_up r
    rw [hp, mem_triangleSides_up_iff] at he
    exact ⟨hr, Or.inl (hp.trans (congrArg Sum.inl he).symm), by simp [channelUpSide]⟩

theorem downTilePort_eq_channel_iff (hSmall : SmallTiles f) {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) (d : EdgeOrientation)
    (hd : d ≠ (GridEdge.ofRhombus r).orientation) (e : RetainedEdge f) :
    downTilePort e = some (.inr (r, d)) ↔ e = channelDownSide hSmall hr d hd := by
  constructor
  · intro h
    cases he : e.val.dualRhombus with
    | none => simp [downTilePort, he] at h
    | some s =>
      have h' : tilePort f (rhombusTriangles s).2 e.val.orientation = .inr (r, d) := by
        simpa [downTilePort, he] using h
      obtain ⟨_, ht, ho⟩ := (tilePort_eq_channel_iff hSmall).mp h'
      obtain ⟨p, hp⟩ := rhombusTriangles_has_down s
      rw [hp] at ht
      have hNext : (rhombusTriangles r).2 = (rhombusTriangles s).2 :=
        (right_eq_of_incident_down ht).trans hp.symm
      apply Subtype.ext
      change e.val = triangleSide (rhombusTriangles r).2 d
      rw [hNext, ← ho]
      apply (triangleSide_eq_of_mem_triangleSides ?_).symm
      rw [hp, mem_triangleSides_down_iff]
      exact ⟨s, he, hp⟩
  · rintro rfl
    let e := channelDownSide hSmall hr d hd
    have hm : e.val ∈ triangleSides (rhombusTriangles r).2 := triangleSide_mem_triangleSides _ _
    obtain ⟨p, hp⟩ := rhombusTriangles_has_down r
    rw [hp, mem_triangleSides_down_iff] at hm
    obtain ⟨s, he, hs⟩ := hm
    have hNext : IncidentRhombus (rhombusTriangles s).2 r := Or.inr (hp.trans hs.symm)
    have ho : e.val.orientation = d := triangleSide_orientation _ _
    change downTilePort e = some (.inr (r, d))
    unfold downTilePort
    rw [he, Option.map_some, ho, tilePort_eq_channel hSmall _ hr hNext]

theorem upTilePort_eq_center_iff {t : UnitTriangle n} (ht : SingletonTile f t)
    (e : RetainedEdge f) : upTilePort e = .inl t ↔ t = .inl e.val.upTriangle := by
  rw [upTilePort, tilePort_eq_center_iff]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h ▸ ht⟩⟩

theorem downTilePort_eq_center_iff {t : UnitTriangle n} (ht : SingletonTile f t)
    (e : RetainedEdge f) : downTilePort e = some (.inl t) ↔ ∃ s : RhombusIndex n,
      e.val.dualRhombus = some s ∧ (rhombusTriangles s).2 = t := by
  cases he : e.val.dualRhombus with
  | none => simp [downTilePort, he]
  | some s =>
    simp only [downTilePort, he, Option.map_some, Option.some.injEq, tilePort_eq_center_iff,
      exists_eq_left']
    exact ⟨And.left, fun h ↦ ⟨h, h.symm ▸ ht⟩⟩

private theorem exists_singletonSide_iff {t : UnitTriangle n} (ht : SingletonTile f t)
    (e : RetainedEdge f) : (∃ d, e = singletonSide ht d) ↔ e.val ∈ triangleSides t := by
  constructor
  · rintro ⟨d, rfl⟩
    exact triangleSide_mem_triangleSides _ _
  · intro h
    exact ⟨e.val.orientation, Subtype.ext (triangleSide_eq_of_mem_triangleSides h).symm⟩

theorem upTilePort_eq_up_center_iff {p : UpTriangle n}
    (ht : SingletonTile f (.inl p)) (e : RetainedEdge f) :
    upTilePort e = .inl (.inl p) ↔ ∃ d, e = singletonSide ht d := by
  rw [exists_singletonSide_iff, mem_triangleSides_up_iff, upTilePort_eq_center_iff ht]
  exact ⟨fun h ↦ (Sum.inl.inj h).symm, fun h ↦ congrArg Sum.inl h.symm⟩

theorem downTilePort_eq_down_center_iff {p : Cone.UpperWindow n}
    (ht : SingletonTile f (.inr p)) (e : RetainedEdge f) :
    downTilePort e = some (.inl (.inr p)) ↔ ∃ d, e = singletonSide ht d := by
  rw [exists_singletonSide_iff, mem_triangleSides_down_iff, downTilePort_eq_center_iff ht]

theorem downTilePort_ne_up_center {p : UpTriangle n}
    (ht : SingletonTile f (.inl p)) (e : RetainedEdge f) :
    downTilePort e ≠ some (.inl (.inl p)) := by
  intro h
  obtain ⟨r, _, hr⟩ := (downTilePort_eq_center_iff ht e).mp h
  obtain ⟨q, hq⟩ := rhombusTriangles_has_down r
  rw [hq] at hr
  contradiction

theorem upTilePort_ne_down_center {p : Cone.UpperWindow n}
    (ht : SingletonTile f (.inr p)) (e : RetainedEdge f) :
    upTilePort e ≠ .inl (.inr p) := by
  intro h
  have he := (upTilePort_eq_center_iff ht e).mp h
  contradiction

@[simp] theorem downTilePort_eq_none_iff (e : RetainedEdge f) :
    downTilePort e = none ↔ e.val.dualRhombus = none := by
  simp [downTilePort]

private theorem sum_if_singletonSides {t : UnitTriangle n} (ht : SingletonTile f t)
    (δ : RetainedEdge f → ℝ) :
    (∑ e, if ∃ d, e = singletonSide ht d then δ e else 0) = ∑ d, δ (singletonSide ht d) := by
  classical
  let a : EdgeOrientation ↪ RetainedEdge f := ⟨singletonSide ht, singletonSide_injective ht⟩
  have hSet : (Finset.univ.filter (fun e : RetainedEdge f ↦ ∃ d, e = singletonSide ht d)) =
      Finset.univ.map a := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact exists_congr fun d ↦ eq_comm
  rw [← Finset.sum_filter, hSet, Finset.sum_map]
  rfl

/-- The three side flows of a singleton triangular tile sum to zero. -/
theorem singleton_flow_sum_zero {t : UnitTriangle n} (ht : SingletonTile f t)
    (δ : RetainedEdge f → ℝ)
    (hFlow : (∑ e, if upTilePort e = .inl t then δ e else 0) =
      ∑ e, if downTilePort e = some (.inl t) then δ e else 0) :
    ∑ d, δ (singletonSide ht d) = 0 := by
  classical
  rcases t with (p | p)
  · simp only [upTilePort_eq_up_center_iff ht, downTilePort_ne_up_center ht, ite_false,
      Finset.sum_const_zero, sum_if_singletonSides ht] at hFlow
    exact hFlow
  · simp only [upTilePort_ne_down_center ht, ite_false, Finset.sum_const_zero,
      downTilePort_eq_down_center_iff ht, sum_if_singletonSides ht] at hFlow
    exact hFlow.symm

/-- A channel's signed balance equation identifies its two side flows. -/
theorem channel_flow_eq (hSmall : SmallTiles f) {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) (d : EdgeOrientation)
    (hd : d ≠ (GridEdge.ofRhombus r).orientation) (δ : RetainedEdge f → ℝ)
    (hFlow : (∑ e, if upTilePort e = .inr (r, d) then δ e else 0) =
      ∑ e, if downTilePort e = some (.inr (r, d)) then δ e else 0) :
    δ (channelUpSide hSmall hr d hd) = δ (channelDownSide hSmall hr d hd) := by
  classical
  simpa [upTilePort_eq_channel_iff hSmall hr d hd,
    downTilePort_eq_channel_iff hSmall hr d hd] using hFlow

end QtSelection.LR.Hive.Saturation
