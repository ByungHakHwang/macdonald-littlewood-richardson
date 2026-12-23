import QtSelection.LR.Hive.Saturation.Flatspace.GridEdges
import QtSelection.LR.Hive.Saturation.Flatspace.PortGraph

/-!
# Ports of triangle and rhombus flatspaces

If a triangle is incident to at most one tight rhombus, its flatspace is
either a single triangle or that rhombus. The retained edges join
one or two distinct ports. The rhombus ports distinguish its two
parallel channels, so a crossing of the channels creates no vertex.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- Incidence of an elementary triangle with a rhombus. -/
def IncidentRhombus (t : UnitTriangle n) (r : RhombusIndex n) : Prop :=
  (rhombusTriangles r).1 = t ∨ (rhombusTriangles r).2 = t

/-- A flatspace containing `t` consists of a single triangle. -/
def SingletonTile (f : Vertex n → ℝ) (t : UnitTriangle n) : Prop :=
  ¬ ∃ r, rhombusSlack r f = 0 ∧ IncidentRhombus t r

/-- Every triangle is incident to at most one tight rhombus. -/
def SmallTiles (f : Vertex n → ℝ) : Prop :=
  ∀ t r s, rhombusSlack r f = 0 → rhombusSlack s f = 0 →
    IncidentRhombus t r → IncidentRhombus t s → r = s

/-- A side is retained in the reduced graph unless it is the interior edge
of a tight rhombus. -/
def GridEdge.Retained (f : Vertex n → ℝ) (e : GridEdge n) : Prop :=
  ∀ r, e.dualRhombus = some r → rhombusSlack r f ≠ 0

abbrev RetainedEdge (f : Vertex n → ℝ) := {e : GridEdge n // e.Retained f}

noncomputable instance (f : Vertex n → ℝ) : Fintype (RetainedEdge f) :=
  Fintype.ofFinite _

/-- A single-triangle center or one of the channels in a tight rhombus. -/
abbrev TilePort (n : ℕ) := UnitTriangle n ⊕ (RhombusIndex n × EdgeOrientation)

/-- The port on the specified side of a triangle. In a tight rhombus,
opposite perimeter sides have the same port. -/
noncomputable def tilePort (f : Vertex n → ℝ) (t : UnitTriangle n) (d : EdgeOrientation) :
    TilePort n := by
  classical
  exact if h : ∃ r, rhombusSlack r f = 0 ∧ IncidentRhombus t r then
    .inr (Classical.choose h, d) else .inl t

theorem tilePort_eq_center {f : Vertex n → ℝ} {t : UnitTriangle n} (d : EdgeOrientation)
    (h : SingletonTile f t) : tilePort f t d = .inl t :=
  dite_eq_right h

theorem tilePort_eq_channel {f : Vertex n → ℝ} (hSmall : SmallTiles f) {t : UnitTriangle n}
    (d : EdgeOrientation) {r : RhombusIndex n} (hr : rhombusSlack r f = 0)
    (ht : IncidentRhombus t r) : tilePort f t d = .inr (r, d) := by
  classical
  let h : ∃ s, rhombusSlack s f = 0 ∧ IncidentRhombus t s := ⟨r, hr, ht⟩
  unfold tilePort
  rw [dite_eq_left h,
    hSmall _ _ _ (Classical.choose_spec h).1 hr (Classical.choose_spec h).2 ht]

private theorem incidentRhombus_of_mem_triangleSides {e : GridEdge n} {t : UnitTriangle n}
    {r : RhombusIndex n} (he : e ∈ triangleSides t) (hr : e.dualRhombus = some r) :
    IncidentRhombus t r := by
  have h := (mem_incidentTriangles_iff e t).mpr he
  rw [incidentTriangles_of_dualRhombus hr] at h
  simpa [IncidentRhombus, eq_comm] using h

/-- Every side of a singleton triangle is retained. -/
theorem retained_of_singletonTile {f : Vertex n → ℝ} {t : UnitTriangle n}
    (h : SingletonTile f t) {e : GridEdge n} (he : e ∈ triangleSides t) : e.Retained f := by
  intro r hr ht
  exact h ⟨r, ht, incidentRhombus_of_mem_triangleSides he hr⟩

/-- Each perimeter side of a tight rhombus in a small-flatspace tiling is
retained. -/
theorem retained_of_on_channel {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    {t : UnitTriangle n} {r : RhombusIndex n} (hr : rhombusSlack r f = 0)
    (ht : IncidentRhombus t r) {e : GridEdge n} (he : e ∈ triangleSides t)
    (hd : e.orientation ≠ (GridEdge.ofRhombus r).orientation) : e.Retained f := by
  intro s hs hs0
  have hEq := hSmall t s r hs0 hr (incidentRhombus_of_mem_triangleSides he hs) ht
  have he' := GridEdge.ofRhombus_of_dualRhombus hs
  rw [hEq] at he'
  exact hd (congrArg GridEdge.orientation he'.symm)

/-- The port incident to a retained edge on its up triangle. -/
noncomputable def upTilePort {f : Vertex n → ℝ} (e : RetainedEdge f) : TilePort n :=
  tilePort f (.inl e.val.upTriangle) e.val.orientation

/-- The port on the down triangle, present on an interior edge only. -/
noncomputable def downTilePort {f : Vertex n → ℝ} (e : RetainedEdge f) : Option (TilePort n) :=
  e.val.dualRhombus.map fun r ↦ tilePort f (rhombusTriangles r).2 e.val.orientation

theorem left_eq_of_incident_up {r : RhombusIndex n} {p : UpTriangle n}
    (h : IncidentRhombus (.inl p) r) : (rhombusTriangles r).1 = .inl p := by
  rcases h with hl | hr
  · exact hl
  obtain ⟨q, hq⟩ := rhombusTriangles_has_down r
  rw [hq] at hr
  contradiction

theorem right_eq_of_incident_down {r : RhombusIndex n} {p : Cone.UpperWindow n}
    (h : IncidentRhombus (.inr p) r) : (rhombusTriangles r).2 = .inr p := by
  rcases h with hl | hr
  · obtain ⟨q, hq⟩ := rhombusTriangles_has_up r
    rw [hq] at hl
    contradiction
  · exact hr

/-- A retained edge meets distinct ports on its two sides. If both sides
were the same rhombus channel, it would be the removed short edge. -/
theorem downTilePort_ne_upTilePort {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    (e : RetainedEdge f) : downTilePort e ≠ some (upTilePort e) := by
  classical
  intro hPort
  cases hD : e.val.dualRhombus with
  | none => simp [downTilePort, hD] at hPort
  | some r =>
    obtain ⟨q, hq⟩ := rhombusTriangles_has_down r
    let tUp : UnitTriangle n := .inl e.val.upTriangle
    let tDown : UnitTriangle n := .inr q
    have hPorts : tilePort f tDown e.val.orientation = tilePort f tUp e.val.orientation := by
      simpa [downTilePort, upTilePort, hD, hq, tUp, tDown] using hPort
    by_cases hUp : SingletonTile f tUp
    · rw [tilePort_eq_center _ hUp] at hPorts
      by_cases hDown : SingletonTile f tDown
      · rw [tilePort_eq_center _ hDown] at hPorts
        have ht : tDown = tUp := Sum.inl.inj hPorts
        change (Sum.inr q : UnitTriangle n) = .inl e.val.upTriangle at ht
        contradiction
      · obtain ⟨s, hs, hst⟩ := not_not.mp hDown
        rw [tilePort_eq_channel hSmall _ hs hst] at hPorts
        contradiction
    · obtain ⟨s, hs, hst⟩ := not_not.mp hUp
      rw [tilePort_eq_channel hSmall _ hs hst] at hPorts
      by_cases hDown : SingletonTile f tDown
      · rw [tilePort_eq_center _ hDown] at hPorts
        contradiction
      · obtain ⟨u, hu, hut⟩ := not_not.mp hDown
        rw [tilePort_eq_channel hSmall _ hu hut] at hPorts
        have hSame : u = s := congrArg Prod.fst (Sum.inr.inj hPorts)
        subst u
        have hUp' : (rhombusTriangles s).1 = tUp := left_eq_of_incident_up hst
        have hDown' : (rhombusTriangles s).2 = tDown := right_eq_of_incident_down hut
        have hMemUp : e.val ∈ triangleSides (rhombusTriangles s).1 := by
          rw [hUp', mem_triangleSides_up_iff]
        have hMemDown : e.val ∈ triangleSides (rhombusTriangles s).2 := by
          rw [hDown']
          change e.val ∈ triangleSides (.inr q)
          rw [← hq, ← GridEdge.ofRhombus_of_dualRhombus hD]
          exact (shortEdge_mem_triangleSides r).2
        have hShort := sharedEdge_eq_ofRhombus s e.val hMemUp hMemDown
        exact e.property s (GridEdge.dualRhombus_eq_some_iff.mpr hShort.symm) hs

/-- The subdivided reduced graph of a hive with small flatspaces. Its side
vertices are exactly the retained edges and its two kinds of ports are
the singleton triangle centers and the separate rhombus channels. -/
noncomputable def smallTilePorts {f : Vertex n → ℝ} (hSmall : SmallTiles f) :
    PiecePorts (RetainedEdge f) (TilePort n) where
  up := upTilePort
  down := downTilePort
  down_ne_up := downTilePort_ne_upTilePort hSmall

end QtSelection.LR.Hive.Saturation
