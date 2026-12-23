import QtSelection.LR.Hive.Measure.LatticeHalfEdgeEndpoints
import QtSelection.LR.Hive.Measure.TransferPaths

/-!
# The finite vertex positions of a transfer path

The transfer vertices are its internal positions. Adjoining the two
endpoints puts each traversed edge between consecutive positions.
-/

namespace QtSelection.LR.Hive.Measure.PositiveLatticeMeasure.TransferPath

open Saturation

variable {n : ℕ} {m : PositiveLatticeMeasure n} {i j : DensityIndex n}

def lastVertex : ∀ {i j : DensityIndex n}, TransferPath m i j → Option (Vertex n)
  | _,_,.nil _ => none
  | _,_,.cons p _ tail => (lastVertex tail).or (some p)

/-- The path's transfer positions with its first and last endpoints included. -/
def positions : ∀ {i j : DensityIndex n} (path : TransferPath m i j),
    Vertex n → Vertex n → Fin (path.length+2) → Vertex n
  | _,_,.nil _,p,q => ![p,q]
  | _,_,.cons x _ tail,p,q => Fin.cases p (positions tail x q)

/-- The edge between two consecutive positions. -/
def edgeAt : ∀ {i j : DensityIndex n} (path : TransferPath m i j), Fin (path.length+1) → DensityIndex n
  | i,_,.nil _ => fun _ ↦ i
  | i,_,.cons _ _ tail => Fin.cases i (edgeAt tail)

@[simp] theorem positions_zero (path : TransferPath m i j) (p q : Vertex n) : path.positions p q 0 = p := by
  cases path <;> rfl

@[simp] theorem edgeAt_zero (path : TransferPath m i j) : path.edgeAt 0 = i := by
  cases path <;> rfl

@[simp] theorem positions_last (path : TransferPath m i j) (p q : Vertex n) :
    path.positions p q (Fin.last (path.length+1)) = q := by
  induction path generalizing p with
  | nil => rfl
  | cons x _ tail ih =>
    change tail.positions x q (Fin.last (tail.length+1)) = q
    exact ih x

@[simp] theorem edgeAt_last (path : TransferPath m i j) : path.edgeAt (Fin.last path.length) = j := by
  induction path with
  | nil => rfl
  | cons _ _ tail ih =>
    change tail.edgeAt (Fin.last tail.length) = _
    exact ih

/-- Every internal position supports the transfer between its two
neighboring edges. -/
theorem transfersAt_internal_position (path : TransferPath m i j) (p q : Vertex n)
    (k : Fin path.length) :
    m.TransfersAt (path.positions p q k.castSucc.succ) (path.edgeAt k.castSucc) (path.edgeAt k.succ) := by
  induction path generalizing p with
  | nil => exact k.elim0
  | cons x h tail ih =>
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · change m.TransfersAt (tail.positions x q 0) _ (tail.edgeAt 0)
      rw [positions_zero,edgeAt_zero]
      exact h
    · exact ih x k'

/-- The first step uses the starting edge at its specified vertex. -/
theorem exists_transfersAt_of_firstVertex (path : TransferPath m i j) {p : Vertex n}
    (hp : path.firstVertex = some p) : ∃ k, m.TransfersAt p i k := by
  cases path with
  | nil => cases hp
  | cons x h tail =>
    have he : x = p := Option.some.inj hp
    exact ⟨_,he ▸ h⟩

/-- A reversible path can leave its ending edge at the last transfer vertex. -/
theorem exists_reverse_transfersAt_of_lastVertex (path : TransferPath m i j) (hR : path.Reversible)
    {q : Vertex n} (hq : path.lastVertex = some q) : ∃ k, m.TransfersAt q j k := by
  induction path with
  | nil => cases hq
  | cons x h tail ih =>
    cases hLast : tail.lastVertex with
    | none =>
      have hX : x = q := Option.some.inj (by simpa only [lastVertex,hLast,Option.none_or] using hq)
      cases tail with
      | nil => exact ⟨_,hX ▸ hR.1⟩
      | cons y hy rest =>
        change rest.lastVertex.or (some y) = none at hLast
        cases hr : rest.lastVertex <;> simp [hr,Option.or] at hLast
    | some y =>
      apply ih hR.2
      simpa only [lastVertex,hLast,Option.some_or] using hq

/-- At consecutive positions of an alternating path, both half-edges
of the traversed density index occur and the positions are different. -/
theorem exists_halfEdges_between_positions (path : TransferPath m i j) (p q : Vertex n)
    (hStartEdge : ∃ a, vertexHalfEdgeIndex p a = some i)
    (hStopEdge : ∃ a, vertexHalfEdgeIndex q a = some j)
    (hFirst : path.firstVertex ≠ some p) (hLast : path.lastVertex ≠ some q)
    (hEmpty : path.length = 0 → p ≠ q) (hAlt : path.Alternates) (k : Fin (path.length+1)) :
    ∃ a b : VertexHalfEdge EdgeOrientation,
      path.positions p q k.castSucc ≠ path.positions p q k.succ ∧
      vertexHalfEdgeIndex (path.positions p q k.castSucc) a = some (path.edgeAt k) ∧
      vertexHalfEdgeIndex (path.positions p q k.succ) b = some (path.edgeAt k) := by
  induction path generalizing p with
  | nil s =>
    have hk : k = 0 := by
      apply Fin.ext
      have hK : k.val < 1 := k.isLt
      change k.val = 0
      omega
    subst k
    obtain ⟨a,ha⟩ := hStartEdge
    obtain ⟨b,hb⟩ := hStopEdge
    exact ⟨a,b,hEmpty rfl,ha,hb⟩
  | cons x h tail ih =>
    have hX := h.2
    obtain ⟨a,b,ha,hb,_⟩ := hX
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · obtain ⟨c,hc⟩ := hStartEdge
      have hPX : p ≠ x := fun he ↦ hFirst (by simp only [firstVertex,he])
      change ∃ u v : VertexHalfEdge EdgeOrientation,
        p ≠ tail.positions x q 0 ∧ vertexHalfEdgeIndex p u = _ ∧
          vertexHalfEdgeIndex (tail.positions x q 0) v = _
      rw [positions_zero]
      exact ⟨c,a,hPX,hc,ha⟩
    · have hLast' : tail.lastVertex ≠ some q := fun he ↦ hLast (by simp only [lastVertex,he,Option.some_or])
      have hEmpty' : tail.length = 0 → x ≠ q := by
        intro he hx
        apply hLast
        have hNone : tail.lastVertex = none := by
          cases tail with
          | nil => rfl
          | cons y hy rest => simp [length] at he
        simp only [lastVertex,hNone,Option.none_or,hx]
      exact ih x ⟨b,hb⟩ hStopEdge hAlt.1 hLast' hEmpty' hAlt.2 k'

/-- Two edges in the same reversible transfer class have an alternating
path, with each local transfer reversible at its own vertex. -/
theorem exists_alternating_reversible_of_mutual_reaches (h : m.Reaches i j) (h' : m.Reaches j i) :
    ∃ path : TransferPath m i j, path.Alternates ∧ path.Reversible := by
  obtain ⟨path,hAlt,_⟩ := exists_shortest_alternating_of_reaches h
    (fun _ _ _ _ he hf ↦ vertexHalfEdgeIndex_eq_of_same_vertex he hf)
  exact ⟨path,hAlt,path.reversible_of_weight_eq ((weight_le_of_reaches h).antisymm (weight_le_of_reaches h'))⟩

end QtSelection.LR.Hive.Measure.PositiveLatticeMeasure.TransferPath
