import QtSelection.LR.Hive.Measure.Planar.Presentation

/-!
# Unit-edge presentation of a lattice measure

Use one directed segment for each valid low-index lattice edge and keep
the original vertex at each endpoint. The third direction is oriented
from the higher endpoint to the lower endpoint.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

namespace LatticePresentation

variable {n : ℕ}

/-- The native low-index condition for each family of lattice edges. -/
def valid (n : ℕ) (d : EdgeOrientation) (j i : ℕ) : Prop :=
  match d with
  | .vertical | .diagonal => j ≤ i ∧ i < n
  | .horizontal => j < i ∧ i ≤ n

instance validDecidable (n : ℕ) (d : EdgeOrientation) (j i : ℕ) : Decidable (valid n d j i) := by
  cases d <;> unfold valid <;> infer_instance

/-- One segment for every admissible direction and low vertex. -/
abbrev Edge (n : ℕ) :=
  {a : EdgeOrientation × Vertex n // valid n a.1 a.2.val.1.val a.2.val.2.val}

private def colStep : EdgeOrientation → ℕ
  | .vertical => 0
  | .horizontal | .diagonal => 1

private def rowStep : EdgeOrientation → ℕ
  | .horizontal => 0
  | .vertical | .diagonal => 1

theorem valid_low {d : EdgeOrientation} {j i : ℕ} (h : valid n d j i) :
    j ≤ i ∧ i ≤ n := by
  cases d <;> simp only [valid] at h <;> omega

private theorem valid_high {d : EdgeOrientation} {j i : ℕ} (h : valid n d j i) :
    j + colStep d ≤ i + rowStep d ∧ i + rowStep d ≤ n := by
  cases d <;> simp only [valid] at h <;> simp only [colStep, rowStep] <;> omega

/-- Cast one lattice vertex to real chart coordinates. -/
def point (p : Vertex n) : ℝ × ℝ := ((p.val.1.val : ℝ), (p.val.2.val : ℝ))

private theorem point_inside (p : Vertex n) : InTriangle (n : ℝ) (point p) := by
  have hj : p.val.1.val ≤ p.val.2.val := p.property
  have hi : p.val.2.val ≤ n := Nat.le_of_lt_succ p.val.2.isLt
  change 0 ≤ (p.val.1.val : ℝ) ∧ (p.val.1.val : ℝ) ≤ p.val.2.val ∧ (p.val.2.val : ℝ) ≤ n
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hj, by exact_mod_cast hi⟩

/-- The higher coordinate endpoint of an undirected unit lattice edge. -/
def high (e : Edge n) : Vertex n :=
  Vertex.chart n (e.val.2.val.1.val + colStep e.val.1) (e.val.2.val.2.val + rowStep e.val.1)
    (valid_high e.property).1 (valid_high e.property).2

private def source (e : Edge n) : Vertex n :=
  if e.val.1 = .diagonal then high e else e.val.2

private def target (e : Edge n) : Vertex n :=
  if e.val.1 = .diagonal then e.val.2 else high e

private theorem aligned (e : Edge n) :
    OrientedSegment e.val.1 (point (source e)) (point (target e)) := by
  rcases e with ⟨⟨d, p⟩, he⟩
  cases d <;> simp [source, target, high, point, Vertex.chart, colStep, rowStep, OrientedSegment,
    lineCoordinate]

/-- The native density indexed by the lower chart coordinates of a unit edge. -/
def edgeDensity (D : LatticeDensities ℝ) (d : EdgeOrientation) : ℕ → ℕ → ℝ :=
  match d with
  | .vertical => D.vertical
  | .horizontal => D.horizontal
  | .diagonal => D.diagonal

private def weight (D : LatticeDensities ℝ) (e : Edge n) : ℝ :=
  edgeDensity D e.val.1 e.val.2.val.1.val e.val.2.val.2.val

private theorem weight_nonneg (D : PositiveLatticeMeasure n) (e : Edge n) : 0 ≤ weight D.val e := by
  rcases e with ⟨⟨d, p⟩, he⟩
  cases d with
  | vertical => exact D.property.2.2 (.vertical _ _ he.1 he.2)
  | horizontal => exact D.property.2.2 (.horizontal _ _ he.1 he.2)
  | diagonal => exact D.property.2.2 (.diagonal _ _ he.1 he.2)

private def ray (D : LatticeDensities ℝ) (d : EdgeOrientation) (p : Vertex n) : ℝ :=
  match d with
  | .vertical => if p.val.2.val = n then D.rightExit p.val.1.val else 0
  | .horizontal => if p.val.1.val = p.val.2.val then D.diagonalExit p.val.2.val else 0
  | .diagonal => if p.val.1.val = 0 then D.leftExit p.val.2.val else 0

private theorem ray_nonneg (D : PositiveLatticeMeasure n) (d : EdgeOrientation) (p : Vertex n) :
    0 ≤ ray D.val d p := by
  have hJ : p.val.1.val ≤ n := Nat.le_of_lt_succ p.val.1.isLt
  have hI : p.val.2.val ≤ n := Nat.le_of_lt_succ p.val.2.isLt
  cases d <;> simp only [ray] <;> split
  · exact D.property.2.2 (.rayRight _ hJ)
  · exact le_rfl
  · exact D.property.2.2 (.rayDiagonal _ hI)
  · exact le_rfl
  · exact D.property.2.2 (.rayLeft _ hI)
  · exact le_rfl


private theorem vertex_eq_iff {p q : Vertex n} :
    p = q ↔ p.val.1.val = q.val.1.val ∧ p.val.2.val = q.val.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hJ, hI⟩
    exact Subtype.ext (Prod.ext (Fin.ext hJ) (Fin.ext hI))

private theorem edgeDensity_eq_zero (D : LatticeDensities ℝ) (hD : D.Supported n)
    (d : EdgeOrientation) (j i : ℕ) (h : ¬ valid n d j i) : edgeDensity D d j i = 0 := by
  cases d with
  | vertical => exact hD.vertical_zero j i h
  | horizontal => exact hD.horizontal_zero j i h
  | diagonal => exact hD.diagonal_zero j i h

private theorem sum_low_indices (D : LatticeDensities ℝ) (hD : D.Supported n)
    (d : EdgeOrientation) (j i : ℕ) :
    (∑ e : Edge n, if e.val.1 = d ∧ e.val.2.val.1.val = j ∧ e.val.2.val.2.val = i
      then weight D e else 0) = edgeDensity D d j i := by
  classical
  by_cases h : valid n d j i
  · let p := Vertex.chart n j i (valid_low h).1 (valid_low h).2
    let a : Edge n := ⟨(d, p), h⟩
    rw [Finset.sum_eq_single a]
    · simp [a, p, weight, Vertex.chart]
    · intro e _ hne
      apply ite_eq_right
      intro he
      have hp : e.val.2 = p := vertex_eq_iff.mpr ⟨he.2.1, he.2.2⟩
      exact hne (Subtype.ext (Prod.ext he.1 hp))
    · simp
  · rw [edgeDensity_eq_zero D hD d j i h]
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    rintro ⟨hd, hJ, hI⟩
    apply h
    simpa only [hd, hJ, hI] using e.property

private theorem onSegment_unit_iff (e : Edge n) (j i : ℕ) :
    OnSegment e.val.1 (point (source e)) (point (target e)) ((j : ℝ), (i : ℝ)) ↔
      e.val.2.val.1.val = j ∧ e.val.2.val.2.val = i := by
  rcases e with ⟨⟨d, p⟩, he⟩
  let a := p.val.1.val
  let b := p.val.2.val
  cases d with
  | vertical =>
    change ((j : ℝ) = a ∧ (b : ℝ) ≤ i ∧ (i : ℝ) < ((b + 1 : ℕ) : ℝ)) ↔ a = j ∧ b = i
    norm_cast
    omega
  | horizontal =>
    change ((i : ℝ) = b ∧ (a : ℝ) ≤ j ∧ (j : ℝ) < ((a + 1 : ℕ) : ℝ)) ↔ a = j ∧ b = i
    norm_cast
    omega
  | diagonal =>
    change ((i : ℝ) - (j : ℝ) = ((b + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) ∧
      (a : ℝ) ≤ j ∧ (j : ℝ) < ((a + 1 : ℕ) : ℝ)) ↔ a = j ∧ b = i
    constructor
    · rintro ⟨hLine, hLo, hHi⟩
      have hLo' : a ≤ j := by exact_mod_cast hLo
      have hHi' : j < a + 1 := by exact_mod_cast hHi
      have hCol : a = j := by omega
      have hCol' : (a : ℝ) = j := by exact_mod_cast hCol
      push_cast at hLine
      have hi' : (b : ℝ) = i := by linarith
      exact ⟨hCol, by exact_mod_cast hi'⟩
    · rintro ⟨hCol, hRow⟩
      simp [hCol, hRow, Nat.cast_add]


private def predDensity (D : LatticeDensities ℝ) (d : EdgeOrientation) (p : Vertex n) : ℝ :=
  if colStep d ≤ p.val.1.val ∧ rowStep d ≤ p.val.2.val then
    edgeDensity D d (p.val.1.val - colStep d) (p.val.2.val - rowStep d) else 0

private theorem sum_low_at_vertex (D : LatticeDensities ℝ) (hD : D.Supported n)
    (d : EdgeOrientation) (p : Vertex n) :
    (∑ e : Edge n, if e.val.1 = d ∧ e.val.2 = p then weight D e else 0) =
      edgeDensity D d p.val.1.val p.val.2.val := by
  classical
  simp_rw [vertex_eq_iff]
  exact sum_low_indices D hD _ _ _

private theorem high_eq_iff (e : Edge n) (p : Vertex n) :
    high e = p ↔ (e.val.2.val.1.val + colStep e.val.1 = p.val.1.val ∧
      e.val.2.val.2.val + rowStep e.val.1 = p.val.2.val) :=
  vertex_eq_iff

private theorem sum_high_at_vertex (D : LatticeDensities ℝ) (hD : D.Supported n)
    (d : EdgeOrientation) (p : Vertex n) :
    (∑ e : Edge n, if e.val.1 = d ∧ high e = p then weight D e else 0) =
      predDensity D d p := by
  classical
  unfold predDensity
  by_cases hp : colStep d ≤ p.val.1.val ∧ rowStep d ≤ p.val.2.val
  · rw [ite_eq_left hp, ← sum_low_indices D hD]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.val.1 = d
    · simp only [he, true_and, high_eq_iff]
      have hEq :
          (e.val.2.val.1.val + colStep d = p.val.1.val ∧ e.val.2.val.2.val + rowStep d = p.val.2.val) ↔
            (e.val.2.val.1.val = p.val.1.val - colStep d ∧
              e.val.2.val.2.val = p.val.2.val - rowStep d) := by omega
      simp only [hEq]
    · simp [he]
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    rintro ⟨he, hHigh⟩
    have ⟨hJ, hI⟩ := (high_eq_iff e p).mp hHigh
    rw [he] at hJ hI
    exact hp ⟨by omega, by omega⟩

private theorem sum_source_at_vertex (D : LatticeDensities ℝ) (hD : D.Supported n)
    (d : EdgeOrientation) (p : Vertex n) :
    (∑ e : Edge n, if e.val.1 = d ∧ source e = p then weight D e else 0) =
      if d = .diagonal then predDensity D d p else edgeDensity D d p.val.1.val p.val.2.val := by
  classical
  have hCond (e : Edge n) :
      (e.val.1 = d ∧ source e = p) ↔
        e.val.1 = d ∧ (if d = .diagonal then high e else e.val.2) = p := by
    by_cases he : e.val.1 = d <;> simp [he, source]
  simp_rw [hCond]
  by_cases hd : d = .diagonal
  · simp only [ite_eq_left hd]
    exact sum_high_at_vertex D hD d p
  · simp only [ite_eq_right hd]
    exact sum_low_at_vertex D hD d p

private theorem sum_target_at_vertex (D : LatticeDensities ℝ) (hD : D.Supported n)
    (d : EdgeOrientation) (p : Vertex n) :
    (∑ e : Edge n, if e.val.1 = d ∧ target e = p then weight D e else 0) =
      if d = .diagonal then edgeDensity D d p.val.1.val p.val.2.val else predDensity D d p := by
  classical
  have hCond (e : Edge n) :
      (e.val.1 = d ∧ target e = p) ↔
        e.val.1 = d ∧ (if d = .diagonal then e.val.2 else high e) = p := by
    by_cases he : e.val.1 = d <;> simp [he, target]
  simp_rw [hCond]
  by_cases hd : d = .diagonal
  · simp only [ite_eq_left hd]
    exact sum_low_at_vertex D hD d p
  · simp only [ite_eq_right hd]
    exact sum_high_at_vertex D hD d p


/-- Boundary vertex carrying the ray at a native raw index. -/
def rayVertex (d : EdgeOrientation) (i : Fin (n + 1)) : Vertex n :=
  match d with
  | .vertical => Vertex.right n i
  | .horizontal => Vertex.diagonal n i
  | .diagonal => Vertex.left n i

theorem rayVertex_injective (d : EdgeOrientation) : Function.Injective (rayVertex (n := n) d) := by
  intro i j he
  cases d
  · exact congrArg (fun p : Vertex n ↦ p.val.1) he
  · exact congrArg (fun p : Vertex n ↦ p.val.1) he
  · exact congrArg (fun p : Vertex n ↦ p.val.2) he

private theorem rayCoordinate_rayVertex (d : EdgeOrientation) (i : Fin (n + 1)) :
    PlanarPresentation.rayCoordinate d (point (rayVertex d i)) = (i.val : ℝ) := by
  cases d <;> rfl

private theorem ray_rayVertex (D : LatticeDensities ℝ) (d : EdgeOrientation) (i : Fin (n + 1)) :
    ray D d (rayVertex d i) = PlanarPresentation.exitArray D d i.val := by
  cases d <;> simp [ray, rayVertex, Vertex.left, Vertex.right, Vertex.diagonal, PlanarPresentation.exitArray]

private theorem ray_zero_of_not_rayVertex (D : LatticeDensities ℝ) (d : EdgeOrientation)
    (p : Vertex n) (h : ¬∃ i, rayVertex d i = p) : ray D d p = 0 := by
  cases d with
  | vertical =>
    simp only [ray]
    apply ite_eq_right
    intro hp
    exact h ⟨p.val.1, vertex_eq_iff.mpr ⟨rfl, hp.symm⟩⟩
  | horizontal =>
    simp only [ray]
    apply ite_eq_right
    intro hp
    exact h ⟨p.val.2, vertex_eq_iff.mpr ⟨hp.symm, rfl⟩⟩
  | diagonal =>
    simp only [ray]
    apply ite_eq_right
    intro hp
    exact h ⟨p.val.2, vertex_eq_iff.mpr ⟨hp.symm, rfl⟩⟩

end LatticePresentation

open LatticePresentation

/-- The planar measure with one unit segment for each native bounded edge. -/
noncomputable def latticePresentation {n : ℕ} (D : PositiveLatticeMeasure n) :
    PlanarPresentation n (Vertex n) (LatticePresentation.Edge n) where
  point := point
  inside := point_inside
  source := source
  target := target
  direction := fun e ↦ e.val.1
  aligned := aligned
  weight := weight D.val
  ray := ray D.val
  weight_nonneg := weight_nonneg D
  ray_nonneg := ray_nonneg D
  right_anchor p h := by
    have hEq : p.val.2.val = n := by
      by_contra hn
      exact h (ite_eq_right hn)
    change (p.val.2.val : ℝ) = n
    exact_mod_cast hEq
  diagonal_anchor p h := by
    have hEq : p.val.1.val = p.val.2.val := by
      by_contra hn
      exact h (ite_eq_right hn)
    change (p.val.1.val : ℝ) = p.val.2.val
    exact_mod_cast hEq
  left_anchor p h := by
    have hEq : p.val.1.val = 0 := by
      by_contra hn
      exact h (ite_eq_right hn)
    change (p.val.1.val : ℝ) = 0
    exact_mod_cast hEq
  diagonal_origin p hp := by
    change (p.val.1.val : ℝ) = 0 at hp
    have hEq : p.val.1.val = 0 := by exact_mod_cast hp
    simp only [ray]
    split
    · next h => rw [← h, hEq, D.property.1.diagonalExit_origin]
    · rfl


/-- The density at every integer chart query equals the native edge
density, including zero for every inadmissible low index. -/
theorem latticePresentation_densityAt {n : ℕ} (D : PositiveLatticeMeasure n)
    (d : EdgeOrientation) (j i : ℕ) :
    (latticePresentation D).densityAt d ((j : ℝ), (i : ℝ)) = edgeDensity D.val d j i := by
  classical
  unfold PlanarPresentation.densityAt
  change (∑ e : Edge n, if e.val.1 = d ∧ OnSegment d (point (source e)) (point (target e))
      ((j : ℝ), (i : ℝ)) then weight D.val e else 0) = _
  have hCond (e : Edge n) :
      (e.val.1 = d ∧ OnSegment d (point (source e)) (point (target e)) ((j : ℝ), (i : ℝ))) ↔
        e.val.1 = d ∧ e.val.2.val.1.val = j ∧ e.val.2.val.2.val = i := by
    by_cases he : e.val.1 = d
    · simp only [← he, true_and]
      exact onSegment_unit_iff e j i
    · simp [he]
  simp_rw [hCond]
  exact sum_low_indices D.val D.property.1 d j i


/-- The planar flux on each lattice vertex is its corresponding native flux. -/
theorem latticePresentation_flux {n : ℕ} (D : PositiveLatticeMeasure n)
    (d : EdgeOrientation) (p : Vertex n) :
    (latticePresentation D).flux d p = match d with
      | .vertical => D.val.flux₁ n p.val.1.val p.val.2.val
      | .horizontal => D.val.flux₂ p.val.1.val p.val.2.val
      | .diagonal => D.val.flux₃ p.val.1.val p.val.2.val := by
  classical
  have hRaw : (latticePresentation D).flux d p =
      ray D.val d p + (∑ e : Edge n, if e.val.1 = d ∧ source e = p then weight D.val e else 0) -
        (∑ e : Edge n, if e.val.1 = d ∧ target e = p then weight D.val e else 0) := by
    unfold PlanarPresentation.flux
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e.val.1 = d ∧ source e = p <;> simp [latticePresentation, he]
    · apply Finset.sum_congr rfl
      intro e _
      by_cases he : e.val.1 = d ∧ target e = p <;> simp [latticePresentation, he]
  rw [hRaw, sum_source_at_vertex D.val D.property.1, sum_target_at_vertex D.val D.property.1]
  have hStep : (0 < p.val.1 ∧ 0 < p.val.2) ↔ 0 < p.val.1 :=
    ⟨And.left, fun h ↦ ⟨h, h.trans_le p.property⟩⟩
  cases d <;> simp [ray, predDensity, edgeDensity, colStep, rowStep, LatticeDensities.flux₁,
    LatticeDensities.flux₂, LatticeDensities.flux₃, hStep, Nat.succ_le_iff, add_comm]

/-- The canonical unit-edge presentation is balanced at every node. -/
theorem latticePresentation_balanced {n : ℕ} (D : PositiveLatticeMeasure n) :
    (latticePresentation D).Balanced := by
  intro p
  simp only [latticePresentation_flux]
  exact D.property.2.1 _ _ p.property (Nat.le_of_lt_succ p.val.2.isLt)


/-- The canonical unit-edge presentation has the native outward exit rays. -/
theorem latticePresentation_hasExits {n : ℕ} (D : PositiveLatticeMeasure n) :
    (latticePresentation D).HasExits D.val := by
  classical
  intro d x
  let a : Fin (n + 1) ↪ Vertex n := ⟨rayVertex d, rayVertex_injective d⟩
  let f (p : Vertex n) := if PlanarPresentation.rayCoordinate d (point p) = x
    then ray D.val d p else 0
  have hSum := Finset.sum_subset (f := f) (Finset.subset_univ (Finset.univ.map a)) (by
    intro p _ hp
    have hn : ¬∃ i, rayVertex d i = p := by
      rintro ⟨i, hi⟩
      exact hp (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [f, ray_zero_of_not_rayVertex D.val d p hn])
  change (∑ p, f p) = _
  rw [← hSum, Finset.sum_map]
  simp [f, a, rayCoordinate_rayVertex, ray_rayVertex, PlanarPresentation.extendExit]


namespace LatticePresentation

variable {n : ℕ}

/-- Source of a native bounded edge in its oriented family. -/
abbrev edgeSource (e : Edge n) : Vertex n := source e

/-- Target of a native bounded edge in its oriented family. -/
abbrev edgeTarget (e : Edge n) : Vertex n := target e

/-- Signed native density on a bounded edge. -/
abbrev edgeWeight (D : LatticeDensities ℝ) (e : Edge n) : ℝ := weight D e

/-- Signed outward ray at a node, zero where that family has no ray. -/
abbrev outwardRay (D : LatticeDensities ℝ) (d : EdgeOrientation) (p : Vertex n) : ℝ := ray D d p

/-- The native flux of a signed lattice density at a native vertex. -/
def nativeFlux (D : LatticeDensities ℝ) (d : EdgeOrientation) (p : Vertex n) : ℝ :=
  match d with
  | .vertical => D.flux₁ n p.val.1.val p.val.2.val
  | .horizontal => D.flux₂ p.val.1.val p.val.2.val
  | .diagonal => D.flux₃ p.val.1.val p.val.2.val

open Classical in
theorem nativeFlux_eq_incidence (D : LatticeDensities ℝ) (hD : D.Supported n)
    (d : EdgeOrientation) (p : Vertex n) :
    nativeFlux D d p = outwardRay D d p +
      (∑ e : Edge n, if e.val.1 = d ∧ edgeSource e = p then edgeWeight D e else 0) -
      (∑ e : Edge n, if e.val.1 = d ∧ edgeTarget e = p then edgeWeight D e else 0) := by
  classical
  rw [sum_source_at_vertex D hD, sum_target_at_vertex D hD]
  have hStep : (0 < p.val.1 ∧ 0 < p.val.2) ↔ 0 < p.val.1 :=
    ⟨And.left, fun h ↦ ⟨h, h.trans_le p.property⟩⟩
  cases d <;> simp [nativeFlux, ray, predDensity, edgeDensity, colStep, rowStep,
    LatticeDensities.flux₁, LatticeDensities.flux₂, LatticeDensities.flux₃, hStep,
    Nat.succ_le_iff, add_comm]

open Classical in
private theorem sum_weighted_edge_incidence (D : LatticeDensities ℝ) (site : Edge n → Vertex n)
    (d : EdgeOrientation) (g : Vertex n → ℝ) :
    (∑ v, g v * (∑ e : Edge n, if e.val.1 = d ∧ site e = v then edgeWeight D e else 0)) =
      ∑ e : Edge n, if e.val.1 = d then g (site e) * edgeWeight D e else 0 := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.val.1 = d
  · simp only [he, true_and, ite_true, mul_ite, mul_zero]
    simp
  · simp [he]

/-- A multiplier constant along the nonzero edges of its family cancels
the signed bounded-edge terms and leaves the weighted outward rays. -/
theorem sum_weighted_nativeFlux_eq_sum_weighted_rays (D : LatticeDensities ℝ)
    (hD : D.Supported n) (d : EdgeOrientation) (g : Vertex n → ℝ)
    (hg : ∀ e : Edge n, e.val.1 = d → edgeWeight D e ≠ 0 →
      g (edgeSource e) = g (edgeTarget e)) :
    (∑ v, g v * nativeFlux D d v) = ∑ v, g v * outwardRay D d v := by
  classical
  simp only [nativeFlux_eq_incidence D hD, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_weighted_edge_incidence]
  have hEq : (∑ e : Edge n, if e.val.1 = d then g (edgeSource e) * edgeWeight D e else 0) =
      ∑ e : Edge n, if e.val.1 = d then g (edgeTarget e) * edgeWeight D e else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.val.1 = d
    · by_cases hw : edgeWeight D e = 0
      · simp [hw]
      · simp [he, hg e he hw]
    · simp [he]
  rw [hEq, add_sub_cancel_right]

/-- A weighted vertex sum of outward rays can be read on the native side
indices, with real coordinates allowed in the multiplier. -/
theorem sum_weighted_outwardRay (D : LatticeDensities ℝ) (d : EdgeOrientation)
    (g : Vertex n → ℝ) :
    (∑ v, g v * outwardRay D d v) =
      ∑ k : Fin (n + 1), g (rayVertex d k) * PlanarPresentation.exitArray D d k.val := by
  classical
  let a : Fin (n + 1) ↪ Vertex n := ⟨rayVertex d, rayVertex_injective d⟩
  let f (p : Vertex n) := g p * outwardRay D d p
  have hSum := Finset.sum_subset (f := f) (Finset.subset_univ (Finset.univ.map a)) (by
    intro p _ hp
    have hn : ¬∃ i, rayVertex d i = p := by
      rintro ⟨i, hi⟩
      exact hp (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [f, ray_zero_of_not_rayVertex D d p hn])
  change (∑ p, f p) = _
  rw [← hSum, Finset.sum_map]
  simp [f, a, ray_rayVertex]

end LatticePresentation

end QtSelection.LR.Hive.Measure
