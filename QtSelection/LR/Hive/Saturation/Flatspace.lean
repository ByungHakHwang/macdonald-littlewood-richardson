import QtSelection.LR.Hive.Saturation.Perturbation
import QtSelection.LR.Hive.Saturation.RegularBoundary

/-!
# Unit triangles and affine labels across flat rhombi

The two orientations cover the triangular lattice by unit triangles. A
rhombus joins one triangle of each orientation. Its slack is zero exactly
when both triangles have the same affine interpolating function.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

variable {n : ℕ}

/-- The first kind of unit triangle has vertices `(j,i)`, `(j,i+1)`, and
`(j+1,i+1)`, for `j ≤ i < n`. -/
abbrev UpTriangle (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- The second kind has vertices `(j,i)`, `(j+1,i)`, and `(j+1,i+1)`, for
`j < i < n`. -/
abbrev UnitTriangle (n : ℕ) := UpTriangle n ⊕ UpperWindow n

private def startVertex : UnitTriangle n → Vertex n
  | .inl ⟨⟨j,i⟩,h⟩ => Vertex.chart n j i h (by omega)
  | .inr ⟨⟨j,i⟩,h⟩ => Vertex.chart n j i h.le (by omega)

private def middleVertex : UnitTriangle n → Vertex n
  | .inl ⟨⟨j,i⟩,h⟩ => by
    have hj : (j : ℕ) ≤ (i : ℕ) := h
    exact Vertex.chart n j (i + 1) (by omega) (by omega)
  | .inr ⟨⟨j,i⟩,h⟩ => by
    have hj : (j : ℕ) < (i : ℕ) := h
    exact Vertex.chart n (j + 1) i (by omega) (by omega)

private def endVertex : UnitTriangle n → Vertex n
  | .inl ⟨⟨j,i⟩,h⟩ => by
    have hj : (j : ℕ) ≤ (i : ℕ) := h
    exact Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)
  | .inr ⟨⟨j,i⟩,h⟩ => by
    have hj : (j : ℕ) < (i : ℕ) := h
    exact Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)

/-- The three vertices of the unit triangle. -/
def triangleVertices (t : UnitTriangle n) : Finset (Vertex n) :=
  {startVertex t, middleVertex t, endVertex t}

/-- The two unit triangles across the short diagonal of a rhombus. -/
def rhombusTriangles : RhombusIndex n → UnitTriangle n × UnitTriangle n
  | .inl ⟨⟨j,i⟩,h⟩ => ⟨.inl ⟨(j,i),h.le⟩, .inr ⟨(j,i),h⟩⟩
  | .inr (.inl ⟨⟨j,i⟩,h⟩) => by
    have hj : (j : ℕ) < (i : ℕ) := h
    let j' : Fin n := ⟨(j : ℕ) + 1, by omega⟩
    exact ⟨.inl ⟨(j', i), Nat.succ_le_of_lt hj⟩, .inr ⟨(j,i),h⟩⟩
  | .inr (.inr ⟨⟨⟨j,i⟩,h⟩,hi⟩) => by
    have hj : (j : ℕ) ≤ (i : ℕ) := h
    change (i : ℕ) + 2 ≤ n at hi
    let j' : Fin n := ⟨j, by omega⟩
    let i₀ : Fin n := ⟨i, by omega⟩
    let i₁ : Fin n := ⟨(i : ℕ) + 1, by omega⟩
    exact ⟨.inl ⟨(j',i₀), hj⟩, .inr ⟨(j',i₁), Nat.lt_succ_of_le hj⟩⟩

/-- Coefficients of an affine function of the two integer coordinates. -/
@[ext] structure AffineLabel where
  deltaJ : ℝ
  deltaI : ℝ
  intercept : ℝ

namespace AffineLabel

def atVertex (a : AffineLabel) (p : Vertex n) : ℝ :=
  a.deltaJ * ((p.val.1 : ℕ) : ℝ) + a.deltaI * ((p.val.2 : ℕ) : ℝ) + a.intercept

private theorem eq_of_gradient_of_atVertex_eq {a b : AffineLabel} (hJ : a.deltaJ = b.deltaJ)
    (hI : a.deltaI = b.deltaI) (p : Vertex n) (hAt : a.atVertex p = b.atVertex p) : a = b := by
  apply AffineLabel.ext hJ hI
  simp only [atVertex, hJ, hI] at hAt
  linarith only [hAt]

end AffineLabel

/-- The unique affine function interpolated from the three unit triangle labels. -/
def triangleAffine (f : Vertex n → ℝ) (t : UnitTriangle n) : AffineLabel :=
  let a := startVertex t
  let b := middleVertex t
  let c := endVertex t
  let dJ := match t with
    | .inl _ => f c - f b
    | .inr _ => f b - f a
  let dI := match t with
    | .inl _ => f b - f a
    | .inr _ => f c - f b
  ⟨dJ, dI, f a - dJ * ((a.val.1 : ℕ) : ℝ) - dI * ((a.val.2 : ℕ) : ℝ)⟩

private theorem triangleAffine_at_start (f : Vertex n → ℝ) (t : UnitTriangle n) :
    (triangleAffine f t).atVertex (startVertex t) = f (startVertex t) := by
  simp only [triangleAffine, AffineLabel.atVertex]
  ring

private theorem triangleAffine_at_middle (f : Vertex n → ℝ) (t : UnitTriangle n) :
    (triangleAffine f t).atVertex (middleVertex t) = f (middleVertex t) := by
  rcases t with ⟨⟨j,i⟩,hji⟩ | ⟨⟨j,i⟩,hji⟩ <;>
    simp only [triangleAffine, AffineLabel.atVertex, startVertex, middleVertex, Vertex.chart,
      Nat.cast_add, Nat.cast_one] <;> ring

private theorem triangleAffine_at_end (f : Vertex n → ℝ) (t : UnitTriangle n) :
    (triangleAffine f t).atVertex (endVertex t) = f (endVertex t) := by
  rcases t with ⟨⟨j,i⟩,hji⟩ | ⟨⟨j,i⟩,hji⟩ <;>
    simp only [triangleAffine, AffineLabel.atVertex, startVertex, endVertex, Vertex.chart,
      Nat.cast_add, Nat.cast_one] <;> ring

theorem triangleAffine_atVertex (f : Vertex n → ℝ) (t : UnitTriangle n) {p : Vertex n}
    (hp : p ∈ triangleVertices t) : (triangleAffine f t).atVertex p = f p := by
  simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact triangleAffine_at_start f t
  · exact triangleAffine_at_middle f t
  · exact triangleAffine_at_end f t

private theorem rhombusTriangles_common_vertex (r : RhombusIndex n) :
    ∃ p, p ∈ triangleVertices (rhombusTriangles r).1 ∧ p ∈ triangleVertices (rhombusTriangles r).2 := by
  rcases r with ⟨⟨j,i⟩,hji⟩ | (⟨⟨j,i⟩,hji⟩ | ⟨⟨⟨j,i⟩,hji⟩,hi⟩)
  · refine ⟨startVertex ((rhombusTriangles (.inl ⟨(j,i),hji⟩)).1), ?_, ?_⟩
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_self ..
  · let r : RhombusIndex n := .inr (.inl ⟨(j,i),hji⟩)
    refine ⟨startVertex (rhombusTriangles r).1, Finset.mem_insert_self .., ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  · let r : RhombusIndex n := .inr (.inr ⟨⟨(j,i),hji⟩,hi⟩)
    refine ⟨startVertex (rhombusTriangles r).2, ?_, Finset.mem_insert_self ..⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

private theorem rhombusSlack_eq_gradients (f : Vertex n → ℝ) (r : RhombusIndex n) :
    rhombusSlack r f = 0 ↔
      (triangleAffine f (rhombusTriangles r).1).deltaJ = (triangleAffine f (rhombusTriangles r).2).deltaJ ∧
      (triangleAffine f (rhombusTriangles r).1).deltaI = (triangleAffine f (rhombusTriangles r).2).deltaI := by
  rcases r with ⟨⟨j,i⟩,hji⟩ | (⟨⟨j,i⟩,hji⟩ | ⟨⟨⟨j,i⟩,hji⟩,hi⟩)
  · have hj : (j : ℕ) < (i : ℕ) := hji
    have hS : rhombusSlack (.inl ⟨(j,i),hji⟩) f =
        f (Vertex.chart n j i (by omega) (by omega)) +
        f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)) -
        (f (Vertex.chart n (j + 1) i (by omega) (by omega)) +
        f (Vertex.chart n j (i + 1) (by omega) (by omega))) := rfl
    simp only [rhombusTriangles, triangleAffine, startVertex, middleVertex, endVertex, hS]
    constructor
    · intro hz
      constructor <;> linarith only [hz]
    · rintro ⟨hJ, _⟩
      linarith only [hJ]
  · have hj : (j : ℕ) < (i : ℕ) := hji
    have hS : rhombusSlack (.inr (.inl ⟨(j,i),hji⟩)) f =
        f (Vertex.chart n (j + 1) i (by omega) (by omega)) +
        f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)) -
        (f (Vertex.chart n j i (by omega) (by omega)) +
        f (Vertex.chart n (j + 2) (i + 1) (by omega) (by omega))) := rfl
    simp only [rhombusTriangles, triangleAffine, startVertex, middleVertex, endVertex, hS]
    constructor
    · intro hz
      exact ⟨by linarith only [hz], trivial⟩
    · rintro ⟨hJ, _⟩
      linarith only [hJ]
  · have hj : (j : ℕ) ≤ (i : ℕ) := hji
    have hn : (i : ℕ) + 2 ≤ n := hi
    have hS : rhombusSlack (.inr (.inr ⟨⟨(j,i),hji⟩,hi⟩)) f =
        f (Vertex.chart n j (i + 1) (by omega) (by omega)) +
        f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)) -
        (f (Vertex.chart n j i hj (by omega)) +
        f (Vertex.chart n (j + 1) (i + 2) (by omega) hn)) := rfl
    simp only [rhombusTriangles, id_eq, triangleAffine, startVertex, middleVertex, endVertex, hS]
    constructor
    · intro hz
      exact ⟨trivial, by linarith only [hz]⟩
    · rintro ⟨_, hI⟩
      linarith only [hI]

/-- Across a unit rhombus, the affine interpolants agree precisely when
that rhombus is flat. -/
theorem triangleAffine_eq_iff_rhombusSlack_eq_zero (f : Vertex n → ℝ) (r : RhombusIndex n) :
    triangleAffine f (rhombusTriangles r).1 = triangleAffine f (rhombusTriangles r).2 ↔
      rhombusSlack r f = 0 := by
  rw [rhombusSlack_eq_gradients]
  constructor
  · intro h
    exact ⟨congrArg AffineLabel.deltaJ h, congrArg AffineLabel.deltaI h⟩
  · rintro ⟨hJ,hI⟩
    obtain ⟨p,hpa,hpb⟩ := rhombusTriangles_common_vertex r
    exact AffineLabel.eq_of_gradient_of_atVertex_eq hJ hI p
      ((triangleAffine_atVertex f _ hpa).trans (triangleAffine_atVertex f _ hpb).symm)

/-- The short diagonal endpoints, in the increasing lattice direction. -/
def rhombusSharedVertices (r : RhombusIndex n) : Vertex n × Vertex n :=
  let t := (rhombusTriangles r).1
  match r with
  | .inl _ => (startVertex t, endVertex t)
  | .inr (.inl _) => (startVertex t, middleVertex t)
  | .inr (.inr _) => (middleVertex t, endVertex t)

/-- The corner opposite the short diagonal from each of the two triangles. -/
def rhombusOppositeVertices (r : RhombusIndex n) : Vertex n × Vertex n :=
  let t := rhombusTriangles r
  match r with
  | .inl _ => (middleVertex t.1, middleVertex t.2)
  | .inr (.inl _) => (endVertex t.1, startVertex t.2)
  | .inr (.inr _) => (startVertex t.1, endVertex t.2)

theorem rhombusSlack_eq_cornerLabels (f : Vertex n → ℝ) (r : RhombusIndex n) :
    rhombusSlack r f = f (rhombusSharedVertices r).1 + f (rhombusSharedVertices r).2 -
      (f (rhombusOppositeVertices r).1 + f (rhombusOppositeVertices r).2) := by
  rcases r with ⟨⟨j,i⟩,hji⟩ | (⟨⟨j,i⟩,hji⟩ | ⟨⟨⟨j,i⟩,hji⟩,hi⟩)
  · let r : RhombusIndex n := .inl ⟨(j,i),hji⟩
    rw [add_comm (f (rhombusOppositeVertices r).1) (f (rhombusOppositeVertices r).2)]
    rfl
  · let r : RhombusIndex n := .inr (.inl ⟨(j,i),hji⟩)
    rw [add_comm (f (rhombusOppositeVertices r).1) (f (rhombusOppositeVertices r).2)]
    rfl
  · rfl

/-- Triangles meet across a flat rhombus in either direction. -/
def FlatAdjacent (f : Vertex n → ℝ) (s t : UnitTriangle n) : Prop :=
  ∃ r, rhombusSlack r f = 0 ∧
    ((rhombusTriangles r).1 = s ∧ (rhombusTriangles r).2 = t ∨
      (rhombusTriangles r).1 = t ∧ (rhombusTriangles r).2 = s)

/-- A flatspace is a connected component of the zero-slack adjacency relation. -/
abbrev SameFlatspace (f : Vertex n → ℝ) := Relation.ReflTransGen (FlatAdjacent f)

theorem triangleAffine_eq_of_sameFlatspace {f : Vertex n → ℝ} {s t : UnitTriangle n}
    (h : SameFlatspace f s t) : triangleAffine f s = triangleAffine f t := by
  induction h with
  | refl => rfl
  | tail _ hAdj ih =>
    rcases hAdj with ⟨r, hr, h | h⟩
    · exact ih.trans (h.1 ▸ h.2 ▸ (triangleAffine_eq_iff_rhombusSlack_eq_zero f r).mpr hr)
    · exact ih.trans (h.1 ▸ h.2 ▸ ((triangleAffine_eq_iff_rhombusSlack_eq_zero f r).mpr hr).symm)

/-- The sides are listed in the order of the boundary slopes. -/
inductive HiveSide where
  | left
  | right
  | diagonal

namespace HiveSide

/-- The border vertex of a side, in its boundary-reading order. -/
def vertex (s : HiveSide) (n : ℕ) (i : Fin (n + 1)) : Vertex n :=
  match s with
  | .left => Vertex.left n i
  | .right => Vertex.right n i
  | .diagonal => Vertex.diagonal n i

/-- The list of boundary slopes on the chosen side. -/
def slopes (s : HiveSide) {R : Type*} (b : HiveBoundary n R) : Fin n → R :=
  match s with
  | .left => b.1
  | .right => b.2.1
  | .diagonal => b.2.2

private theorem slopes_boundary (s : HiveSide) (h : Hive n ℝ) (i : Fin n) :
    s.slopes (boundary h) i = h.val (s.vertex n i.succ) - h.val (s.vertex n i.castSucc) := by
  cases s <;> rfl

private theorem strictAnti_slopes_of_regular (s : HiveSide) {b : HiveBoundary n ℝ}
    (h : RegularBoundary b) : StrictAnti (s.slopes b) := by
  cases s
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private def affineSlope (s : HiveSide) (a : AffineLabel) : ℝ :=
  match s with
  | .left => a.deltaI
  | .right => a.deltaJ
  | .diagonal => a.deltaI + a.deltaJ

private theorem affineLabel_step (s : HiveSide) (a : AffineLabel) (i : Fin n) :
    a.atVertex (s.vertex n i.succ) - a.atVertex (s.vertex n i.castSucc) = s.affineSlope a := by
  cases s <;> simp [vertex, AffineLabel.atVertex, affineSlope,
    Vertex.left, Vertex.right, Vertex.diagonal] <;> ring

end HiveSide

/-- Three consecutive regular border labels cannot agree with the same
affine function. -/
theorem not_three_consecutive_border_vertices_on_affine (h : Hive n ℝ)
    (hReg : RegularBoundary (boundary h)) (s : HiveSide) (a : AffineLabel)
    {i j : Fin n} (hConsecutive : j.val = i.val + 1)
    (hLabel₀ : a.atVertex (s.vertex n i.castSucc) = h.val (s.vertex n i.castSucc))
    (hLabel₁ : a.atVertex (s.vertex n i.succ) = h.val (s.vertex n i.succ))
    (hLabel₂ : a.atVertex (s.vertex n j.succ) = h.val (s.vertex n j.succ)) : False := by
  have hMid : j.castSucc = i.succ := Fin.ext hConsecutive
  have hLess : i < j := by
    change i.val < j.val
    omega
  have hSlope₁ : s.slopes (boundary h) i = s.affineSlope a := by
    rw [HiveSide.slopes_boundary, ← hLabel₀, ← hLabel₁]
    exact s.affineLabel_step a i
  have hSlope₂ : s.slopes (boundary h) j = s.affineSlope a := by
    rw [HiveSide.slopes_boundary, hMid, ← hLabel₁, ← hLabel₂, ← hMid]
    exact s.affineLabel_step a j
  have hStrict := s.strictAnti_slopes_of_regular hReg hLess
  rw [hSlope₁, hSlope₂] at hStrict
  exact (lt_irrefl _) hStrict

end QtSelection.LR.Hive.Saturation
