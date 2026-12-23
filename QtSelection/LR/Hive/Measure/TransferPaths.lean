import QtSelection.LR.Hive.Measure.LatticeRootEdges

/-!
# Shortest paths of native transfers

Two successive transfers at the same vertex can be replaced by one
transfer. A shortest chain therefore goes through opposite endpoints
of its intermediate edges. Constant density makes all its turns reversible.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

namespace VertexHalfEdge

variable {ι : Type*}

/-- Two turns at one balanced vertex can be shortened to one unless
the initial and final half-edges coincide. -/
theorem Transfers.trans_of_ne {w : VertexHalfEdge ι → ℝ} {a b c : VertexHalfEdge ι}
    (hBal : Balanced w) (hNonnegative : ∀ x, 0 ≤ w x) (hPos : 0 < w a)
    (hab : Transfers w a b) (hbc : Transfers w b c)
    (hac : a ≠ c) : Transfers w a c := by
  rcases a with ⟨s,i⟩
  rcases b with ⟨t,j⟩
  rcases c with ⟨u,k⟩
  rcases hab with ⟨hSign,_,hA⟩ | ⟨hSign,hDir,l,_,hA⟩
  · change s = t at hSign
    subst t
    rcases hbc with ⟨hSign,_,_⟩ | ⟨_,_,l,_,hB⟩
    · change s = u at hSign
      subst u
      exact Or.inl ⟨rfl,fun he ↦ hac (Prod.ext rfl he),hA⟩
    · exfalso
      have hFlux := hBal i l
      have hOpp := hNonnegative (!s,l)
      change w (s,l) = 0 at hB
      cases s <;> simp only [Bool.not_false,Bool.not_true] at hA hOpp <;>
        linarith only [hPos,hFlux,hA,hB,hOpp]
  · change i = j at hDir
    subst j
    have ht : t = !s := by cases s <;> cases t <;> simp_all
    subst t
    rcases hbc with ⟨_,_,hB⟩ | ⟨hSign₂,hDir₂,_,_,_⟩
    · exfalso
      change w (!(!s),i) = 0 at hB
      rw [Bool.not_not] at hB
      exact hPos.ne' hB
    · change i = k at hDir₂
      subst k
      have hu : s = u := by cases s <;> cases u <;> simp_all
      exact (hac (Prod.ext hu rfl)).elim

end VertexHalfEdge

namespace PositiveLatticeMeasure

variable {n : ℕ}

/-- A specified lattice vertex witnessing a positive transfer. -/
def TransfersAt (m : PositiveLatticeMeasure n) (p : Vertex n) (i j : DensityIndex n) : Prop :=
  0 < m.val.atIndex i ∧ ∃ e f : VertexHalfEdge EdgeOrientation,
    vertexHalfEdgeIndex p e = some i ∧ vertexHalfEdgeIndex p f = some j ∧
    VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) e f

theorem TransfersAt.transfersTo {m : PositiveLatticeMeasure n} {p : Vertex n} {i j : DensityIndex n}
    (h : m.TransfersAt p i j) : m.TransfersTo i j := ⟨h.1,p,h.2⟩

theorem TransfersAt.reverse_of_eq {m : PositiveLatticeMeasure n} {p : Vertex n} {i j : DensityIndex n}
    (h : m.TransfersAt p i j) (hEq : m.val.atIndex i = m.val.atIndex j) : m.TransfersAt p j i := by
  obtain ⟨hPos,e,f,he,hf,hTrans⟩ := h
  have hE : m.val.vertexHalfEdgeWeight p e = m.val.vertexHalfEdgeWeight p f := by
    unfold LatticeDensities.vertexHalfEdgeWeight
    rw [he,hf]
    exact hEq
  exact ⟨hEq ▸ hPos,f,e,hf,he,hTrans.reverse_of_eq
    (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p) hE⟩

/-- A same-vertex pair of transfers shortens to a single transfer. -/
theorem TransfersAt.trans_of_ne {m : PositiveLatticeMeasure n} {p : Vertex n} {i j k : DensityIndex n}
    (hIndex : ∀ e f : VertexHalfEdge EdgeOrientation,
      vertexHalfEdgeIndex p e = some j → vertexHalfEdgeIndex p f = some j → e = f)
    (h₁ : m.TransfersAt p i j) (h₂ : m.TransfersAt p j k) (hNe : i ≠ k) : m.TransfersAt p i k := by
  obtain ⟨hi,a,b,ha,hb,hab⟩ := h₁
  obtain ⟨_,b',c,hb',hc,hbc⟩ := h₂
  have hMid := hIndex b b' hb hb'
  subst b'
  have hPos : 0 < m.val.vertexHalfEdgeWeight p a := by
    unfold LatticeDensities.vertexHalfEdgeWeight
    rw [ha]
    exact hi
  have hHalf : a ≠ c := fun he ↦ hNe (Option.some.inj (ha.symm.trans (he ▸ hc)))
  exact ⟨hi,a,c,ha,hc,hab.trans_of_ne
    (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p)
    (m.vertexHalfEdgeWeight_nonnegative p) hPos hbc hHalf⟩

/-- An indexed transfer path records a witnessing vertex for every step. -/
inductive TransferPath (m : PositiveLatticeMeasure n) : DensityIndex n → DensityIndex n → Type where
  | nil (i : DensityIndex n) : TransferPath m i i
  | cons {i j k : DensityIndex n} (p : Vertex n) (h : m.TransfersAt p i j)
      (tail : TransferPath m j k) : TransferPath m i k

namespace TransferPath

variable {m : PositiveLatticeMeasure n} {i j k : DensityIndex n}

def append : ∀ {i j k : DensityIndex n}, TransferPath m i j → TransferPath m j k → TransferPath m i k
  | _,_,_,.nil _,q => q
  | _,_,_,.cons p h tail,q => .cons p h (append tail q)

def length : ∀ {i j : DensityIndex n}, TransferPath m i j → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ _ tail => length tail+1

def firstVertex : TransferPath m i j → Option (Vertex n)
  | .nil _ => none
  | .cons p _ _ => some p

/-- Successive transfers are at distinct vertices. -/
def Alternates : ∀ {i j : DensityIndex n}, TransferPath m i j → Prop
  | _,_,.nil _ => True
  | _,_,.cons p _ tail => tail.firstVertex ≠ some p ∧ Alternates tail

/-- Each turn can be reversed at its own witnessing vertex. -/
def Reversible : ∀ {i j : DensityIndex n}, TransferPath m i j → Prop
  | _,_,.nil _ => True
  | _,_,.cons (i := i) (j := j) p _ tail => m.TransfersAt p j i ∧ Reversible tail

theorem nonempty_of_reaches (h : m.Reaches i j) : Nonempty (TransferPath m i j) := by
  induction h with
  | refl => exact ⟨.nil _⟩
  | tail _ hStep ih =>
    obtain ⟨path⟩ := ih
    obtain ⟨hPos,p,hAt⟩ := hStep
    exact ⟨path.append (.cons p ⟨hPos,hAt⟩ (.nil _))⟩

theorem reaches (path : TransferPath m i j) : m.Reaches i j := by
  induction path with
  | nil => exact .refl
  | cons _ h _ ih => exact (Relation.ReflTransGen.single h.transfersTo).trans ih

theorem reversible_of_weight_eq (path : TransferPath m i j) (hEq : m.val.atIndex i = m.val.atIndex j) :
    path.Reversible := by
  induction path with
  | nil => trivial
  | cons _ h tail ih =>
    have hEqStep := (weight_le_of_transfersTo h.transfersTo).antisymm
      ((weight_le_of_reaches tail.reaches).trans_eq hEq.symm)
    exact ⟨h.reverse_of_eq hEqStep,ih (hEqStep.symm.trans hEq)⟩

theorem alternates_of_shortest (path : TransferPath m i j)
    (hIndex : ∀ (p : Vertex n) (e f : VertexHalfEdge EdgeOrientation) (s : DensityIndex n),
      vertexHalfEdgeIndex p e = some s → vertexHalfEdgeIndex p f = some s → e = f)
    (hShort : ∀ other : TransferPath m i j, path.length ≤ other.length) : path.Alternates := by
  induction path with
  | nil => trivial
  | @cons a b c p h tail ih =>
    refine ⟨?_,ih (fun q ↦ Nat.le_of_succ_le_succ (hShort (.cons p h q)))⟩
    cases tail with
    | nil => intro hFirst; cases hFirst
    | @cons _ d _ q h' rest =>
      intro hFirst
      change some q = some p at hFirst
      obtain rfl := Option.some.inj hFirst
      by_cases hEq : a = d
      · subst d
        have hL := hShort rest
        change rest.length+1+1 ≤ rest.length at hL
        omega
      · have hOne := h.trans_of_ne (fun e f he hf ↦ hIndex q e f b he hf) h' hEq
        have hL := hShort (.cons q hOne rest)
        change rest.length+1+1 ≤ rest.length+1 at hL
        omega

/-- Native reachability has a shortest witness alternating through
distinct endpoint vertices at each intermediate edge. -/
theorem exists_shortest_alternating_of_reaches (h : m.Reaches i j)
    (hIndex : ∀ (p : Vertex n) (e f : VertexHalfEdge EdgeOrientation) (s : DensityIndex n),
      vertexHalfEdgeIndex p e = some s → vertexHalfEdgeIndex p f = some s → e = f) :
    ∃ path : TransferPath m i j, path.Alternates ∧ ∀ other : TransferPath m i j, path.length ≤ other.length := by
  classical
  obtain ⟨p⟩ := nonempty_of_reaches h
  have hExists : ∃ l, ∃ q : TransferPath m i j, q.length = l := ⟨p.length,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hExists
  have hLeast (other : TransferPath m i j) : q.length ≤ other.length :=
    hq ▸ Nat.find_min' hExists ⟨other,rfl⟩
  exact ⟨q,q.alternates_of_shortest hIndex hLeast,hLeast⟩

end TransferPath

end PositiveLatticeMeasure

end QtSelection.LR.Hive.Measure
