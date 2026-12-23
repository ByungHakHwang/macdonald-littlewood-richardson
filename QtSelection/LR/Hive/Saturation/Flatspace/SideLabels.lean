import QtSelection.LR.Hive.Saturation.Flatspace.LabelIntegrality
import QtSelection.LR.Hive.Saturation.Flatspace.PortIncidence

/-!
# Signed side labels of triangular and rhombus tiles

The vertical and horizontal sides are read in the increasing coordinate
directions. The diagonal is read in the decreasing direction. These signs
give a zero sum at each triangle and identify opposite sides of a flat
rhombus without signs.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

variable {n : ℕ}

/-- The signed difference of the labels at the ends of a grid side. -/
def GridEdge.signedLabel {A : Type*} [AddCommGroup A] (f : Vertex n → A) : GridEdge n → A
  | .vertical ⟨⟨j, i⟩, h⟩ => by
    have h' : (j : ℕ) ≤ (i : ℕ) := h
    exact f (Vertex.chart n j (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n j i h' (by omega))
  | .horizontal ⟨⟨j, i⟩, h⟩ => by
    have h' : (j : ℕ) ≤ (i : ℕ) := h
    exact f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n j (i + 1) (by omega) (by omega))
  | .diagonal ⟨⟨j, i⟩, h⟩ => by
    have h' : (j : ℕ) ≤ (i : ℕ) := h
    exact f (Vertex.chart n j i h' (by omega)) -
      f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))

/-- The signed slope of an affine label in each of the three directions. -/
def AffineLabel.signedSlope (a : AffineLabel) : EdgeOrientation → ℝ
  | .vertical => a.deltaI
  | .horizontal => a.deltaJ
  | .diagonal => -(a.deltaJ + a.deltaI)

theorem chart_row_congr {j i i' : ℕ} {hji : j ≤ i} {hi : i ≤ n}
    {hji' : j ≤ i'} {hi' : i' ≤ n} (h : i = i') :
    Vertex.chart n j i hji hi = Vertex.chart n j i' hji' hi' := by
  subst i'
  rfl

/-- A side reads the corresponding signed slope of its triangle's affine
interpolant. -/
theorem signedLabel_triangleSide_eq_signedSlope (f : Vertex n → ℝ) (t : UnitTriangle n)
    (d : EdgeOrientation) :
    (triangleSide t d).signedLabel f = (triangleAffine f t).signedSlope d := by
  rcases t with (⟨⟨j,i⟩,hji⟩ | ⟨⟨j,i⟩,hji⟩)
  · have h' : (j : ℕ) ≤ (i : ℕ) := hji
    cases d with
    | vertical => rfl
    | horizontal => rfl
    | diagonal =>
      let a := f (Vertex.chart n j i h' (by omega))
      let b := f (Vertex.chart n j (i + 1) (by omega) (by omega))
      let c := f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
      change a - c = -(c - b + (b - a))
      abel
  · have h' : (j : ℕ) < (i : ℕ) := hji
    cases d with
    | vertical => rfl
    | horizontal =>
      have h : (i : ℕ) - 1 + 1 = i := by omega
      change f (Vertex.chart n (j + 1) ((i : ℕ) - 1 + 1) (by omega) (by omega)) -
          f (Vertex.chart n j ((i : ℕ) - 1 + 1) (by omega) (by omega)) =
        f (Vertex.chart n (j + 1) i (by omega) (by omega)) -
          f (Vertex.chart n j i (by omega) (by omega))
      rw [chart_row_congr (j := (j : ℕ) + 1) h, chart_row_congr (j := (j : ℕ)) h]
    | diagonal =>
      let a := f (Vertex.chart n j i h'.le (by omega))
      let b := f (Vertex.chart n (j + 1) i (by omega) (by omega))
      let c := f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
      change a - c = -(b - a + (c - b))
      abel

/-- The three signed labels of any elementary triangle sum to zero. -/
theorem sum_signedLabel_triangleSide (f : Vertex n → ℝ) (t : UnitTriangle n) :
    ∑ d : EdgeOrientation, (triangleSide t d).signedLabel f = 0 := by
  simp_rw [signedLabel_triangleSide_eq_signedSlope]
  have hu : (Finset.univ : Finset EdgeOrientation) = {.vertical, .horizontal, .diagonal} := by
    ext d
    cases d <;> simp
  rw [hu]
  simp [AffineLabel.signedSlope]

/-- The parallel sides of the two triangles in a tight rhombus have equal
signed labels. In the short-edge direction this is the common side. -/
theorem signedLabel_eq_of_tight_rhombus {f : Vertex n → ℝ} {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) (d : EdgeOrientation) :
    (triangleSide (rhombusTriangles r).1 d).signedLabel f =
      (triangleSide (rhombusTriangles r).2 d).signedLabel f := by
  simp_rw [signedLabel_triangleSide_eq_signedSlope]
  rw [(triangleAffine_eq_iff_rhombusSlack_eq_zero f r).mpr hr]

private theorem signedLabel_mem_of_boundary_differences (f : Vertex n → ℝ) (L : AddSubgroup ℝ)
    (hLeft : ∀ i : Fin n, f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) ∈ L)
    (hRight : ∀ i : Fin n, f (Vertex.right n i.succ) - f (Vertex.right n i.castSucc) ∈ L)
    (hDiagonal : ∀ i : Fin n, f (Vertex.diagonal n i.succ) - f (Vertex.diagonal n i.castSucc) ∈ L)
    {e : GridEdge n} (he : e.dualRhombus = none) : e.signedLabel f ∈ L := by
  classical
  rcases e with (⟨⟨j,i⟩,hji⟩ | ⟨⟨j,i⟩,hji⟩ | ⟨⟨j,i⟩,hji⟩)
  · have h0 : (j : ℕ) = 0 := by
      by_contra hne
      have hPos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hne
      simp [GridEdge.dualRhombus, hPos] at he
    have hFin : j = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := Fin.ext h0
    subst j
    exact hLeft i
  · have hi : (i : ℕ) + 1 = n := by
      by_contra hne
      have hGe : (i : ℕ) + 2 ≤ n := by omega
      simp [GridEdge.dualRhombus, hGe] at he
    have hji' : (j : ℕ) ≤ (i : ℕ) := hji
    have hAtRight (x : Fin (n + 1)) (hx : (x : ℕ) ≤ (i : ℕ) + 1) :
        Vertex.chart n x (i + 1) hx (by omega) = Vertex.right n x := by
      exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hi))
    change f (Vertex.chart n j.succ (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n j.castSucc (i + 1) (by omega) (by omega)) ∈ L
    rw [hAtRight j.succ (by omega), hAtRight j.castSucc (by omega)]
    exact hRight j
  · have hj : j = i := by
      by_contra hne
      have hLt : j < i := lt_of_le_of_ne hji hne
      simp [GridEdge.dualRhombus, hLt] at he
    subst j
    change f (Vertex.diagonal n i.castSucc) - f (Vertex.diagonal n i.succ) ∈ L
    rw [← neg_sub (f (Vertex.diagonal n i.succ))]
    exact L.neg_mem (hDiagonal i)

/-- Boundary side labels of a hive with integral boundary lie in the
integer additive subgroup of the reals. -/
theorem signedLabel_integral_of_boundary {b : HiveBoundary n ℤ}
    (h : Hive.Fibre (Hive.realBoundary b)) {e : GridEdge n} (he : e.dualRhombus = none) :
    e.signedLabel h.val.val ∈ (Int.castAddHom ℝ).range := by
  refine signedLabel_mem_of_boundary_differences h.val.val _ ?_ ?_ ?_ he
  · intro i
    refine ⟨b.1 i, ?_⟩
    rw [← Hive.boundary_left, h.property]
    rfl
  · intro i
    refine ⟨b.2.1 i, ?_⟩
    rw [← Hive.boundary_right, h.property]
    rfl
  · intro i
    refine ⟨b.2.2 i, ?_⟩
    rw [← Hive.boundary_diagonal, h.property]
    rfl

/-- The removed short side of a tight rhombus is minus the sum of its two
retained sides in the up triangle. Thus integral retained-side labels imply
integrality of every unit-side label. -/
theorem signedLabel_mem_of_retained {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    (L : AddSubgroup ℝ) (hRet : ∀ e : RetainedEdge f, e.val.signedLabel f ∈ L)
    (e : GridEdge n) : e.signedLabel f ∈ L := by
  classical
  by_cases he : e.Retained f
  · exact hRet ⟨e, he⟩
  · unfold GridEdge.Retained at he
    push Not at he
    obtain ⟨r, hr, hr0⟩ := he
    have hEdge := GridEdge.ofRhombus_of_dualRhombus hr
    let t := (rhombusTriangles r).1
    let d := e.orientation
    have hSide : triangleSide t d = e := by
      apply triangleSide_eq_of_mem_triangleSides
      rw [← hEdge]
      exact (shortEdge_mem_triangleSides r).1
    have hOther : (∑ c ∈ Finset.univ.erase d, (triangleSide t c).signedLabel f) ∈ L := by
      apply L.sum_mem
      intro c hc
      have hc' : c ≠ d := (Finset.mem_erase.mp hc).1
      have hRet' : (triangleSide t c).Retained f :=
        retained_of_on_channel hSmall hr0 (Or.inl rfl) (triangleSide_mem_triangleSides t c) (by
          rwa [triangleSide_orientation, hEdge])
      exact hRet ⟨triangleSide t c, hRet'⟩
    have hSum := Finset.add_sum_erase Finset.univ
      (fun c ↦ (triangleSide t c).signedLabel f) (Finset.mem_univ d)
    rw [sum_signedLabel_triangleSide, hSide] at hSum
    rw [eq_neg_of_add_eq_zero_left hSum]
    exact L.neg_mem hOther

/-- Integral labels on the sides of the reduced graph determine integral
labels at all the vertices of the hive. -/
theorem exists_integer_labels_of_integral_retained_sides {b : HiveBoundary n ℤ}
    (h : Hive.Fibre (Hive.realBoundary b)) (hSmall : SmallTiles h.val.val)
    (hRet : ∀ e : RetainedEdge h.val.val, e.val.signedLabel h.val.val ∈ (Int.castAddHom ℝ).range) :
    ∃ f : Vertex n → ℤ, ∀ p, (f p : ℝ) = h.val.val p := by
  apply exists_integer_labels_of_integral_upTriangle_gradients h
  intro t
  have hs := signedLabel_mem_of_retained hSmall _ hRet (triangleSide (.inl t) .horizontal)
  rw [signedLabel_triangleSide_eq_signedSlope, AffineLabel.signedSlope] at hs
  show (triangleAffine h.val.val (.inl t)).deltaJ ∈ (Int.castAddHom ℝ).range
  exact hs

private theorem eq_short_of_orientation_of_mem_triangleSides {t : UnitTriangle n}
    {r : RhombusIndex n} (ht : IncidentRhombus t r) {e : GridEdge n} (he : e ∈ triangleSides t)
    (ho : e.orientation = (GridEdge.ofRhombus r).orientation) : e = GridEdge.ofRhombus r := by
  have hs : GridEdge.ofRhombus r ∈ triangleSides t := by
    rcases ht with h | h
    · rw [← h]
      exact (shortEdge_mem_triangleSides r).1
    · rw [← h]
      exact (shortEdge_mem_triangleSides r).2
  exact (triangleSide_eq_of_mem_triangleSides he).symm.trans
    (by rw [ho]; exact triangleSide_eq_of_mem_triangleSides hs)

private theorem tight_nonshort_of_incident_channel {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    {r : RhombusIndex n} {d : EdgeOrientation} {e : RetainedEdge f}
    (hInc : (smallTilePorts hSmall).incident e (.inr (r, d))) :
    rhombusSlack r f = 0 ∧ d ≠ (GridEdge.ofRhombus r).orientation := by
  change upTilePort e = .inr (r, d) ∨ downTilePort e = some (.inr (r, d)) at hInc
  have hNotShort {t : UnitTriangle n} (hMem : e.val ∈ triangleSides t)
      (hPort : tilePort f t e.val.orientation = .inr (r, d)) :
      rhombusSlack r f = 0 ∧ d ≠ (GridEdge.ofRhombus r).orientation := by
    obtain ⟨hr, ht, ho⟩ := (tilePort_eq_channel_iff hSmall).mp hPort
    refine ⟨hr, fun hShort ↦ ?_⟩
    have he := eq_short_of_orientation_of_mem_triangleSides ht hMem (ho.trans hShort)
    exact e.property r (GridEdge.dualRhombus_eq_some_iff.mpr he.symm) hr
  rcases hInc with hUp | hDown
  · exact hNotShort ((mem_triangleSides_up_iff _ _).mpr rfl) hUp
  · cases hDual : e.val.dualRhombus with
    | none => simp [downTilePort, hDual] at hDown
    | some s =>
        have he : e.val ∈ triangleSides (rhombusTriangles s).2 := by
          rw [← GridEdge.ofRhombus_of_dualRhombus hDual]
          exact (shortEdge_mem_triangleSides s).2
        have hPort : tilePort f (rhombusTriangles s).2 e.val.orientation = .inr (r, d) := by
          simpa [downTilePort, hDual] using hDown
        exact hNotShort he hPort

private theorem singleton_of_incident_center {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    {t : UnitTriangle n} {e : RetainedEdge f} (hInc : (smallTilePorts hSmall).incident e (.inl t)) :
    SingletonTile f t := by
  change upTilePort e = .inl t ∨ downTilePort e = some (.inl t) at hInc
  rcases hInc with hUp | hDown
  · obtain ⟨he, hs⟩ := tilePort_eq_center_iff.mp hUp
    exact he ▸ hs
  · cases hDual : e.val.dualRhombus with
    | none => simp [downTilePort, hDual] at hDown
    | some r =>
        have hPort : tilePort f (rhombusTriangles r).2 e.val.orientation = .inl t := by
          simpa [downTilePort, hDual] using hDown
        obtain ⟨he, hs⟩ := tilePort_eq_center_iff.mp hPort
        exact he ▸ hs

private theorem incident_center_iff {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    {t : UnitTriangle n} (ht : SingletonTile f t) (e : RetainedEdge f) :
    (smallTilePorts hSmall).incident e (.inl t) ↔ ∃ d, e = singletonSide ht d := by
  change (upTilePort e = .inl t ∨ downTilePort e = some (.inl t)) ↔ _
  rcases t with p | p
  · rw [upTilePort_eq_up_center_iff ht, or_iff_left (downTilePort_ne_up_center ht e)]
  · rw [or_iff_right (upTilePort_ne_down_center ht e), downTilePort_eq_down_center_iff ht]

private theorem sum_signedLabel_incident_center {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    (t : UnitTriangle n)
    [DecidablePred (fun e : RetainedEdge f ↦ (smallTilePorts hSmall).incident e (.inl t))] :
    ∑ e ∈ Finset.univ.filter (fun e : RetainedEdge f ↦ (smallTilePorts hSmall).incident e (.inl t)),
      e.val.signedLabel f = 0 := by
  classical
  by_cases ht : SingletonTile f t
  · let a : EdgeOrientation ↪ RetainedEdge f := ⟨singletonSide ht, singletonSide_injective ht⟩
    have hSet : Finset.univ.filter (fun e ↦ (smallTilePorts hSmall).incident e (.inl t)) =
        Finset.univ.map a := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        incident_center_iff hSmall ht]
      exact exists_congr fun d ↦ eq_comm
    rw [hSet, Finset.sum_map]
    exact sum_signedLabel_triangleSide f t
  · refine Finset.sum_eq_zero fun e he ↦ False.elim (ht (singleton_of_incident_center hSmall (e := e) ?_))
    exact (Finset.mem_filter.mp he).2

/-- In an acyclic small-tile graph, the triangle zero sums and rhombus
channel identities propagate boundary labels in `L` to every retained side. -/
theorem retained_signedLabel_mem_of_acyclic {f : Vertex n → ℝ} (hSmall : SmallTiles f)
    (hAcyclic : (smallTilePorts hSmall).graph.IsAcyclic) (L : AddSubgroup ℝ)
    (hBoundary : ∀ e : GridEdge n, e.dualRhombus = none → e.signedLabel f ∈ L) :
    ∀ e : RetainedEdge f, e.val.signedLabel f ∈ L := by
  let _ : DecidableEq (TilePort n) := Classical.decEq _
  let relay : TilePort n → Prop
    | .inl _ => False
    | .inr (r, d) => rhombusSlack r f = 0 ∧ d ≠ (GridEdge.ofRhombus r).orientation
  let label : TilePort n → ℝ
    | .inl _ => 0
    | .inr (r, d) => (triangleSide (rhombusTriangles r).1 d).signedLabel f
  apply (smallTilePorts hSmall).sideLabel_mem_of_acyclic hAcyclic L
    (fun e ↦ e.val.signedLabel f) label relay
  · intro e he
    exact hBoundary e.val (downTilePort_eq_none_iff e |>.mp he)
  · rintro (t | ⟨r,d⟩) hp e he
    · exact False.elim hp
    · obtain ⟨hr, hd⟩ := hp
      change upTilePort e = .inr (r,d) ∨ downTilePort e = some (.inr (r,d)) at he
      rcases he with hUp | hDown
      · rw [(upTilePort_eq_channel_iff hSmall hr d hd e).mp hUp]
        rfl
      · rw [(downTilePort_eq_channel_iff hSmall hr d hd e).mp hDown]
        exact (signedLabel_eq_of_tight_rhombus hr d).symm
  · rintro (t | ⟨r,d⟩) hp
    · exact False.elim hp
    · obtain ⟨hr, hd⟩ := hp
      let eUp := channelUpSide hSmall hr d hd
      let eDown := channelDownSide hSmall hr d hd
      have hUp : (smallTilePorts hSmall).incident eUp (.inr (r,d)) :=
        Or.inl ((upTilePort_eq_channel_iff hSmall hr d hd eUp).mpr rfl)
      have hDown : (smallTilePorts hSmall).incident eDown (.inr (r,d)) :=
        Or.inr ((downTilePort_eq_channel_iff hSmall hr d hd eDown).mpr rfl)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.one_lt_card_iff.mpr
      exact ⟨.inl eUp, .inl eDown, (SimpleGraph.mem_neighborFinset _ _ _).mpr hUp,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hDown,
        fun he ↦ channelUpSide_ne_channelDownSide hSmall hr d hd (Sum.inl.inj he)⟩
  · rintro (t | ⟨r,d⟩) hp
    · exact sum_signedLabel_incident_center hSmall t
    · refine Finset.sum_eq_zero fun e he ↦ False.elim (hp ?_)
      exact tight_nonshort_of_incident_channel hSmall (Finset.mem_filter.mp he).2

/-- All retained side labels of an acyclic small-tile hive with integral
boundary are integral. -/
theorem retained_signedLabel_integral_of_acyclic {b : HiveBoundary n ℤ}
    (h : Hive.Fibre (Hive.realBoundary b)) (hSmall : SmallTiles h.val.val)
    (hAcyclic : (smallTilePorts hSmall).graph.IsAcyclic) :
    ∀ e : RetainedEdge h.val.val, e.val.signedLabel h.val.val ∈ (Int.castAddHom ℝ).range :=
  retained_signedLabel_mem_of_acyclic hSmall hAcyclic _
    (fun _ ↦ signedLabel_integral_of_boundary h)

/-- Buch's side-label propagation proves integrality of a real hive with
integral boundary when its small-flatspace graph is acyclic. -/
theorem exists_integer_labels_of_acyclic_smallTilePorts {b : HiveBoundary n ℤ}
    (h : Hive.Fibre (Hive.realBoundary b)) (hSmall : SmallTiles h.val.val)
    (hAcyclic : (smallTilePorts hSmall).graph.IsAcyclic) :
    ∃ f : Vertex n → ℤ, ∀ p, (f p : ℝ) = h.val.val p :=
  exists_integer_labels_of_integral_retained_sides h hSmall
    (retained_signedLabel_integral_of_acyclic h hSmall hAcyclic)

end QtSelection.LR.Hive.Saturation
