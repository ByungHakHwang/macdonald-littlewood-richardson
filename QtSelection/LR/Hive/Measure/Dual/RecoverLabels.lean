import QtSelection.LR.Hive.Measure.Dual.StableVertices
import QtSelection.LR.Hive.Saturation.Flatspace.Potential

/-!
# Recovering labels from dual coordinates

Matching tangential coordinates across rhombi gives a consistent assignment
of increments along primal lattice edges. The closed edge assignment
determines a normalized label function by discrete integration.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ}

/-- The two placements of an interior dual edge have the same line coordinate. -/
def CompatibleDualCoordinates (x : UnitTriangle n → ℝ × ℝ) : Prop :=
  ∀ r : RhombusIndex n,
    lineCoordinate (reflectedDirection (GridEdge.ofRhombus r).orientation) (x (rhombusTriangles r).1) =
      lineCoordinate (reflectedDirection (GridEdge.ofRhombus r).orientation) (x (rhombusTriangles r).2)

/-- The increment on an edge read from the triangle above it. -/
def edgeRead (x : UnitTriangle n → ℝ × ℝ) (e : GridEdge n) : ℝ :=
  lineCoordinate (reflectedDirection e.orientation) (x (.inl e.upTriangle))

/-- Every incident triangle makes the same reading when the coordinates match. -/
theorem edgeRead_eq_of_mem_triangleSides {x : UnitTriangle n → ℝ × ℝ}
    (hx : CompatibleDualCoordinates x) {e : GridEdge n} {t : UnitTriangle n}
    (ht : e ∈ triangleSides t) :
    edgeRead x e = lineCoordinate (reflectedDirection e.orientation) (x t) := by
  unfold edgeRead
  rcases t with p | p
  · rw [(mem_triangleSides_up_iff e p).mp ht]
  · obtain ⟨r, he, hr⟩ := (mem_triangleSides_down_iff e p).mp ht
    rw [← GridEdge.ofRhombus_of_dualRhombus he, GridEdge.upTriangle_ofRhombus, ← hr]
    exact hx r

private def upAt (j i : ℕ) (hji : j ≤ i) (hin : i < n) : UpTriangle n :=
  ⟨(⟨j, hji.trans_lt hin⟩, ⟨i, hin⟩), hji⟩

/-- Read the increments from the dual coordinates, with zero outside the native grid. -/
def dualCoordinateIncrements (x : UnitTriangle n → ℝ × ℝ) : GridIncrements ℝ where
  vertical j i := if h : j ≤ i ∧ i < n then
      edgeRead x (.vertical (upAt j i h.1 h.2)) else 0
  horizontal j i := if h : j < i ∧ i ≤ n then
      edgeRead x (.horizontal (upAt j (i - 1) (by omega) (by omega))) else 0
  diagonal j i := if h : j ≤ i ∧ i < n then
      edgeRead x (.diagonal (upAt j i h.1 h.2)) else 0

theorem dualCoordinateIncrements_up (x : UnitTriangle n → ℝ × ℝ) (p : UpTriangle n) :
    let e := dualCoordinateIncrements x
    let j := p.val.1.val
    let i := p.val.2.val
    e.vertical j i = (x (.inl p)).1 ∧
      e.horizontal j (i + 1) = (x (.inl p)).2 - (x (.inl p)).1 ∧
      e.diagonal j i = (x (.inl p)).2 := by
  rcases p with ⟨⟨j, i⟩, hji⟩
  have hj : j.val ≤ i.val := hji
  have hi := i.isLt
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [dualCoordinateIncrements, dite_eq_left (And.intro hj hi)]
    rfl
  · have h : j.val < i.val + 1 ∧ i.val + 1 ≤ n := by omega
    simp only [dualCoordinateIncrements, dite_eq_left h]
    have hp : upAt j.val (i.val + 1 - 1) (by omega) (by omega) =
        (⟨(j, i), hji⟩ : UpTriangle n) := by
      apply Subtype.ext
      refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
      change i.val + 1 - 1 = i.val
      omega
    change edgeRead x (.horizontal (upAt j.val (i.val + 1 - 1) _ _)) = _
    rw [hp]
    rfl
  · simp only [dualCoordinateIncrements, dite_eq_left (And.intro hj hi)]
    rfl

theorem dualCoordinateIncrements_down {x : UnitTriangle n → ℝ × ℝ}
    (hx : CompatibleDualCoordinates x) (p : UpperWindow n) :
    let e := dualCoordinateIncrements x
    let j := p.val.1.val
    let i := p.val.2.val
    e.vertical (j + 1) i = (x (.inr p)).1 ∧
      e.horizontal j i = (x (.inr p)).2 - (x (.inr p)).1 ∧
      e.diagonal j i = (x (.inr p)).2 := by
  rcases p with ⟨⟨j, i⟩, hji⟩
  have hj : j.val < i.val := hji
  have hi := i.isLt
  let t : UnitTriangle n := .inr ⟨(j, i), hji⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h : j.val + 1 ≤ i.val ∧ i.val < n := ⟨hj, hi⟩
    simpa only [dualCoordinateIncrements, dite_eq_left h, t, upAt, triangleSide,
      GridEdge.orientation, reflectedDirection, lineCoordinate] using
      edgeRead_eq_of_mem_triangleSides hx (triangleSide_mem_triangleSides t .vertical)
  · have h : j.val < i.val ∧ i.val ≤ n := ⟨hj, hi.le⟩
    simpa only [dualCoordinateIncrements, dite_eq_left h, t, upAt, triangleSide,
      GridEdge.orientation, reflectedDirection, lineCoordinate] using
      edgeRead_eq_of_mem_triangleSides hx (triangleSide_mem_triangleSides t .horizontal)
  · simpa only [dualCoordinateIncrements, dite_eq_left (And.intro hj.le hi), t, upAt, triangleSide,
      GridEdge.orientation, reflectedDirection, lineCoordinate] using
      edgeRead_eq_of_mem_triangleSides hx (triangleSide_mem_triangleSides t .diagonal)

/-- Every elementary triangle closes because its diagonal increment is the
sum of its vertical and horizontal increments. -/
theorem dualCoordinateIncrements_closed {x : UnitTriangle n → ℝ × ℝ}
    (hx : CompatibleDualCoordinates x) : (dualCoordinateIncrements x).Closed n := by
  constructor
  · intro j i hji hin
    let p := upAt j i hji hin
    obtain ⟨hV, hH, hD⟩ := dualCoordinateIncrements_up x p
    change (dualCoordinateIncrements x).vertical j i = _ at hV
    change (dualCoordinateIncrements x).horizontal j (i + 1) = _ at hH
    change (dualCoordinateIncrements x).diagonal j i = _ at hD
    rw [hV, hH, hD]
    abel
  · intro j i hji hin
    let p : UpperWindow n := ⟨(⟨j, hji.trans hin⟩, ⟨i, hin⟩), hji⟩
    obtain ⟨hV, hH, hD⟩ := dualCoordinateIncrements_down hx p
    change (dualCoordinateIncrements x).vertical (j + 1) i = _ at hV
    change (dualCoordinateIncrements x).horizontal j i = _ at hH
    change (dualCoordinateIncrements x).diagonal j i = _ at hD
    rw [hV, hH, hD]
    abel

/-- Integrate the increments to obtain the normalized primal labels. -/
def recoverLabels (x : UnitTriangle n → ℝ × ℝ) : Vertex n → ℝ :=
  (dualCoordinateIncrements x).potential n

@[simp] theorem recoverLabels_origin (x : UnitTriangle n → ℝ × ℝ) :
    recoverLabels x (Vertex.origin n) = 0 :=
  (dualCoordinateIncrements x).potential_origin

private theorem isPotential_iff_slopes (e : GridIncrements ℝ) (f : Vertex n → ℝ) :
    e.IsPotential f ↔ f (Vertex.origin n) = 0 ∧
      (∀ j i, j ≤ i → i < n → verticalSlope f j i = e.vertical j i) ∧
      (∀ j i, j < i → i ≤ n → horizontalSlope f j i = e.horizontal j i) ∧
      (∀ j i, j ≤ i → i < n → diagonalSlope f j i = e.diagonal j i) := by
  constructor
  · intro hf
    refine ⟨hf.origin, ?_, ?_, ?_⟩
    · intro j i hji hin
      rw [verticalSlope, valueAt_chart f (j := j) (i := i + 1) (by omega) (by omega),
        valueAt_chart f hji hin.le]
      exact hf.vertical j i hji hin
    · intro j i hji hin
      rw [horizontalSlope, valueAt_chart f (j := j + 1) (i := i) (by omega) hin,
        valueAt_chart f hji.le hin]
      exact hf.horizontal j i hji hin
    · intro j i hji hin
      rw [diagonalSlope, valueAt_chart f (j := j + 1) (i := i + 1) (by omega) (by omega), valueAt_chart f hji hin.le]
      exact hf.diagonal j i hji hin
  · rintro ⟨h0, hV, hH, hD⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · intro j i hji hin
      rw [← hV j i hji hin, verticalSlope, valueAt_chart f (j := j) (i := i + 1) (by omega) (by omega),
        valueAt_chart f hji hin.le]
    · intro j i hji hin
      rw [← hH j i hji hin, horizontalSlope, valueAt_chart f (j := j + 1) (i := i) (by omega) hin,
        valueAt_chart f hji.le hin]
    · intro j i hji hin
      rw [← hD j i hji hin, diagonalSlope, valueAt_chart f (j := j + 1) (i := i + 1) (by omega) (by omega),
        valueAt_chart f hji hin.le]

/-- The reflected dual position of each reconstructed triangle is the prescribed coordinate. -/
theorem reflectedDualPoint_recoverLabels {x : UnitTriangle n → ℝ × ℝ}
    (hx : CompatibleDualCoordinates x) (t : UnitTriangle n) :
    reflectedDualPoint (recoverLabels x) (.inl t) = x t := by
  let f := recoverLabels x
  let e := dualCoordinateIncrements x
  have hp : e.IsPotential f := e.potential_spec (dualCoordinateIncrements_closed hx)
  obtain ⟨_, hV, _, hD⟩ := (isPotential_iff_slopes e f).mp hp
  change reflectedDualPoint f _ = _
  rw [reflectedDualPoint_triangle]
  rcases t with p | p
  · obtain ⟨hI, _, hDiag⟩ := triangleAffine_up_slopes f p
    obtain ⟨heI, _, heD⟩ := dualCoordinateIncrements_up x p
    have hj : p.val.1.val ≤ p.val.2.val := p.property
    have hi := p.val.2.isLt
    apply Prod.ext
    · exact hI.trans ((hV _ _ hj hi).trans heI)
    · have hSum := hDiag.trans ((hD _ _ hj hi).trans heD)
      change (triangleAffine f (.inl p)).deltaJ + (triangleAffine f (.inl p)).deltaI = _
      linarith only [hSum]
  · obtain ⟨hI, _, hDiag⟩ := triangleAffine_down_slopes f p
    obtain ⟨heI, _, heD⟩ := dualCoordinateIncrements_down hx p
    have hj : p.val.1.val < p.val.2.val := p.property
    have hi := p.val.2.isLt
    apply Prod.ext
    · exact hI.trans ((hV _ _ hj hi).trans heI)
    · have hSum := hDiag.trans ((hD _ _ hj.le hi).trans heD)
      change (triangleAffine f (.inr p)).deltaJ + (triangleAffine f (.inr p)).deltaI = _
      linarith only [hSum]

private theorem isPotential_of_reflectedDualPoint {x : UnitTriangle n → ℝ × ℝ}
    {f : Vertex n → ℝ} (h0 : f (Vertex.origin n) = 0)
    (hPoint : ∀ t, reflectedDualPoint f (.inl t) = x t) :
    (dualCoordinateIncrements x).IsPotential f := by
  let e := dualCoordinateIncrements x
  have hUp (p : UpTriangle n) :
      let j := p.val.1.val
      let i := p.val.2.val
      verticalSlope f j i = e.vertical j i ∧
        horizontalSlope f j (i + 1) = e.horizontal j (i + 1) ∧
        diagonalSlope f j i = e.diagonal j i := by
    obtain ⟨hI, hJ, hSum⟩ := triangleAffine_up_slopes f p
    obtain ⟨heI, heJ, heSum⟩ := dualCoordinateIncrements_up x p
    have hfst := congrArg Prod.fst (hPoint (.inl p))
    have hsnd := congrArg Prod.snd (hPoint (.inl p))
    rw [reflectedDualPoint_triangle] at hfst hsnd
    dsimp only at hfst hsnd ⊢
    exact ⟨by linarith only [hI, heI, hfst],
      by linarith only [hJ, heJ, hfst, hsnd], by linarith only [hSum, heSum, hsnd]⟩
  refine (isPotential_iff_slopes e f).mpr ⟨h0, ?_, ?_, ?_⟩
  · intro j i hji hin
    exact (hUp (upAt j i hji hin)).1
  · intro j i hji hin
    have h := (hUp (upAt j (i - 1) (by omega) (by omega))).2.1
    change horizontalSlope f j (i - 1 + 1) = e.horizontal j (i - 1 + 1) at h
    simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using h
  · intro j i hji hin
    exact (hUp (upAt j i hji hin)).2.2

/-- The reflected coordinates uniquely determine every normalized label. -/
theorem eq_recoverLabels_of_reflectedDualPoint {x : UnitTriangle n → ℝ × ℝ}
    {f : Vertex n → ℝ} (h0 : f (Vertex.origin n) = 0)
    (hPoint : ∀ t, reflectedDualPoint f (.inl t) = x t) :
    f = recoverLabels x :=
  (dualCoordinateIncrements x).eq_potential (isPotential_of_reflectedDualPoint h0 hPoint)

/-- The reflected coordinates of any vertex labeling are compatible. -/
theorem compatibleDualCoordinates_reflectedDualPoint (f : Vertex n → ℝ) :
    CompatibleDualCoordinates (fun t ↦ reflectedDualPoint f (.inl t)) := by
  intro r
  have h := reflectedDualPoint_sub_eq f (GridEdge.ofRhombus r)
  change reflectedDualPoint f (dualTarget (GridEdge.ofRhombus r)) -
    reflectedDualPoint f (.inl (.inl (GridEdge.ofRhombus r).upTriangle)) = _ at h
  rw [dualTarget_of_interior (GridEdge.dualRhombus_ofRhombus r),
    GridEdge.upTriangle_ofRhombus] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  cases hDir : reflectedDirection (GridEdge.ofRhombus r).orientation <;>
    simp only [hDir, nativeDirectionVector, lineCoordinate, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, mul_neg] at h₁ h₂ ⊢ <;>
    linarith only [h₁, h₂]

end QtSelection.LR.Hive.Measure.Inflation
