import QtSelection.LR.Hive.Saturation.Flatspace.RealTriangle
import QtSelection.LR.Hive.Saturation.Flatspace.SupportingPlane

/-!
# Real contact regions of hive supporting planes

The region where a given triangle's affine function is minimal among all
the triangle affine functions is convex. At the lattice vertices, minimality
is equivalent to agreement with the hive label.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

namespace AffineLabel

/-- Evaluate the triangle's affine function on real chart coordinates. -/
def atPoint (a : AffineLabel) (x : ℝ × ℝ) : ℝ :=
  a.deltaJ * x.1 + a.deltaI * x.2 + a.intercept

@[simp] theorem atPoint_vertexPoint (a : AffineLabel) (p : Vertex n) :
    a.atPoint (vertexPoint p) = a.atVertex p := rfl

/-- Evaluate an affine function at a combination whose coefficients sum to one. -/
theorem atPoint_combo (a : AffineLabel) (x y : ℝ × ℝ) {r s : ℝ}
    (h : r + s = 1) : a.atPoint (r • x + s • y) = r * a.atPoint x + s * a.atPoint y := by
  change a.deltaJ * (r * x.1 + s * y.1) + a.deltaI * (r * x.2 + s * y.2) + a.intercept =
    r * (a.deltaJ * x.1 + a.deltaI * x.2 + a.intercept) +
      s * (a.deltaJ * y.1 + a.deltaI * y.2 + a.intercept)
  linear_combination -a.intercept * h

end AffineLabel

/-- The closed real triangle underlying the hive chart. -/
def realHiveTriangle (n : ℕ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ (n : ℝ)}

theorem vertexPoint_mem_realHiveTriangle (p : Vertex n) :
    vertexPoint p ∈ realHiveTriangle n := by
  change 0 ≤ (p.val.1.val : ℝ) ∧ (p.val.1.val : ℝ) ≤ (p.val.2.val : ℝ) ∧
    (p.val.2.val : ℝ) ≤ (n : ℝ)
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr p.property,
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp p.val.2.isLt)⟩

theorem convex_realHiveTriangle (n : ℕ) : Convex ℝ (realHiveTriangle n) := by
  rintro x ⟨hx₀, hx₁, hx₂⟩ y ⟨hy₀, hy₁, hy₂⟩ r s hr hs hrs
  change 0 ≤ r * x.1 + s * y.1 ∧ r * x.1 + s * y.1 ≤ r * x.2 + s * y.2 ∧
    r * x.2 + s * y.2 ≤ (n : ℝ)
  refine ⟨add_nonneg (mul_nonneg hr hx₀) (mul_nonneg hs hy₀), ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hx₁ hr) (mul_le_mul_of_nonneg_left hy₁ hs)
  · calc
      r * x.2 + s * y.2 ≤ r * n + s * n :=
        add_le_add (mul_le_mul_of_nonneg_left hx₂ hr) (mul_le_mul_of_nonneg_left hy₂ hs)
      _ = n := by rw [← add_mul, hrs, one_mul]

private theorem convex_affine_comparison (a b : AffineLabel) :
    Convex ℝ {x : ℝ × ℝ | a.atPoint x ≤ b.atPoint x} := by
  intro x hx y hy r s hr hs hrs
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [a.atPoint_combo x y hrs, b.atPoint_combo x y hrs]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs)

private theorem convex_affine_equality (a b : AffineLabel) :
    Convex ℝ {x : ℝ × ℝ | a.atPoint x = b.atPoint x} := by
  intro x hx y hy r s _ _ hrs
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [a.atPoint_combo x y hrs, b.atPoint_combo x y hrs, hx, hy]

/-- If an affine comparison holds on a set, equality at a point of its
convex hull gives a convex combination of points of equality. -/
theorem mem_convexHull_affine_equality {s : Set (ℝ × ℝ)} {a b : AffineLabel}
    (h : ∀ x ∈ s, a.atPoint x ≤ b.atPoint x) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ s) (he : a.atPoint p = b.atPoint p) :
    p ∈ convexHull ℝ {x ∈ s | a.atPoint x = b.atPoint x} := by
  let F : Set (ℝ × ℝ) := convexHull ℝ {x ∈ s | a.atPoint x = b.atPoint x}
  let D : Set (ℝ × ℝ) := {x | a.atPoint x < b.atPoint x ∨ x ∈ F}
  have hEq {x : ℝ × ℝ} (hx : x ∈ F) : a.atPoint x = b.atPoint x :=
    convexHull_min (fun _ hz => hz.2) (convex_affine_equality a b) hx
  have hLe {x : ℝ × ℝ} (hx : x ∈ D) : a.atPoint x ≤ b.atPoint x :=
    hx.elim le_of_lt (fun hx => (hEq hx).le)
  have hConvex : Convex ℝ D := by
    intro x hx y hy r t hr ht hrt
    by_cases hr0 : r = 0
    · have ht1 : t = 1 := by linarith
      simpa only [hr0, ht1, zero_smul, one_smul, zero_add] using hy
    by_cases ht0 : t = 0
    · have hr1 : r = 1 := by linarith
      simpa only [ht0, hr1, zero_smul, one_smul, add_zero] using hx
    change a.atPoint (r • x + t • y) < b.atPoint (r • x + t • y) ∨ r • x + t • y ∈ F
    rcases hx with hx | hx
    · left
      rw [a.atPoint_combo x y hrt, b.atPoint_combo x y hrt]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (lt_of_le_of_ne hr (Ne.symm hr0)))
        (mul_le_mul_of_nonneg_left (hLe hy) ht)
    · rcases hy with hy | hy
      · left
        rw [a.atPoint_combo x y hrt, b.atPoint_combo x y hrt]
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hEq hx).le hr)
          (mul_lt_mul_of_pos_left hy (lt_of_le_of_ne ht (Ne.symm ht0)))
      · exact Or.inr (convex_convexHull ℝ _ hx hy hr ht hrt)
  have hSub : s ⊆ D := fun x hx =>
    (h x hx).lt_or_eq.elim Or.inl (fun hxe => Or.inr (subset_convexHull ℝ _ ⟨hx, hxe⟩))
  exact (convexHull_min hSub hConvex hp).resolve_left (not_lt_of_ge he.ge)

/-- Points of the hive domain at which the supplied affine function is at
most every unit triangle's affine function. -/
def contactRegion (f : Vertex n → ℝ) (a : AffineLabel) : Set (ℝ × ℝ) :=
  realHiveTriangle n ∩ ⋂ t : UnitTriangle n, {x | a.atPoint x ≤ (triangleAffine f t).atPoint x}

theorem convex_contactRegion (f : Vertex n → ℝ) (a : AffineLabel) :
    Convex ℝ (contactRegion f a) :=
  (convex_realHiveTriangle n).inter (convex_iInter fun _ => convex_affine_comparison _ _)

theorem vertexPoint_mem_contactRegion_of_eq {f : Vertex n → ℝ} (hf : RhombusConcave f)
    {a : AffineLabel} {p : Vertex n} (hp : a.atVertex p = f p) :
    vertexPoint p ∈ contactRegion f a := by
  refine ⟨vertexPoint_mem_realHiveTriangle p, Set.mem_iInter.mpr fun t => ?_⟩
  simpa only [Set.mem_ofPred_eq, AffineLabel.atPoint_vertexPoint, hp] using
    label_le_triangleAffine hf t p

/-- A lattice vertex in a triangle is in the contact region of a supporting
plane precisely when the plane takes the label at that vertex. -/
theorem vertexPoint_mem_contactRegion_iff {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (t : UnitTriangle n) (p : Vertex n) :
    vertexPoint p ∈ contactRegion f (triangleAffine f t) ↔ (triangleAffine f t).atVertex p = f p := by
  refine ⟨fun hc => ?_, vertexPoint_mem_contactRegion_of_eq hf⟩
  have hn : 0 < n := by
    rcases t with ⟨⟨j, i⟩, hj⟩ | ⟨⟨j, i⟩, hj⟩ <;> exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨u, hu⟩ := exists_mem_triangleVertices hn p
  have h := Set.mem_iInter.mp hc.2 u
  exact le_antisymm
    (by simpa only [Set.mem_ofPred_eq, AffineLabel.atPoint_vertexPoint, triangleAffine_atVertex f u hu]
      using h)
    (label_le_triangleAffine hf t p)

theorem convexHull_triangleRealVertices_subset_contactRegion {f : Vertex n → ℝ}
    (hf : RhombusConcave f) (t : UnitTriangle n) :
    convexHull ℝ (triangleRealVertices t) ⊆ contactRegion f (triangleAffine f t) := by
  refine convexHull_min ?_ (convex_contactRegion _ _)
  rintro _ ⟨p, hp, rfl⟩
  exact vertexPoint_mem_contactRegion_of_eq hf (triangleAffine_atVertex f t hp)

/-- On the convex hull of a triangle, that triangle supplies the minimum
among the hive's affine functions. -/
theorem triangleAffine_le_on_triangle_hull {f : Vertex n → ℝ} (hf : RhombusConcave f)
    {t : UnitTriangle n} {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (triangleRealVertices t))
    (u : UnitTriangle n) :
    (triangleAffine f t).atPoint x ≤ (triangleAffine f u).atPoint x :=
  Set.mem_iInter.mp (convexHull_triangleRealVertices_subset_contactRegion hf t hx).2 u

/-- Over a triangle the contact region of another triangle is the equality
set of the two affine functions. -/
theorem contactRegion_inter_triangle_hull {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (t u : UnitTriangle n) :
    contactRegion f (triangleAffine f t) ∩ convexHull ℝ (triangleRealVertices u) =
    {x ∈ convexHull ℝ (triangleRealVertices u) |
      (triangleAffine f t).atPoint x = (triangleAffine f u).atPoint x} := by
  ext x
  constructor
  · rintro ⟨hc, hx⟩
    exact ⟨hx, le_antisymm (Set.mem_iInter.mp hc.2 u) (triangleAffine_le_on_triangle_hull hf hx t)⟩
  · rintro ⟨hx, he⟩
    refine ⟨⟨(convexHull_triangleRealVertices_subset_contactRegion hf u hx).1, ?_⟩, hx⟩
    exact Set.mem_iInter.mpr fun v => he.le.trans (triangleAffine_le_on_triangle_hull hf hx v)

/-- Within each unit triangle, a contact region is the convex hull of the
vertices at which the supporting plane agrees with the hive label. -/
theorem contactRegion_inter_triangle_hull_eq_convexHull {f : Vertex n → ℝ}
    (hf : RhombusConcave f) (t u : UnitTriangle n) :
    contactRegion f (triangleAffine f t) ∩ convexHull ℝ (triangleRealVertices u) =
      convexHull ℝ (vertexPoint '' {p ∈ (triangleVertices u : Set (Vertex n)) |
        (triangleAffine f t).atVertex p = f p}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · intro x hx
    have hEq := (Set.ext_iff.mp (contactRegion_inter_triangle_hull hf t u) x).mp hx
    apply convexHull_mono ?_ (mem_convexHull_affine_equality
      (fun y hy => triangleAffine_le_on_triangle_hull hf (subset_convexHull ℝ _ hy) t)
      hEq.1 hEq.2.symm)
    rintro _ ⟨⟨p, hp, rfl⟩, ha⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    simpa only [AffineLabel.atPoint_vertexPoint, triangleAffine_atVertex f u hp] using ha.symm
  · rintro _ ⟨p, ⟨hp, he⟩, rfl⟩
    exact ⟨vertexPoint_mem_contactRegion_of_eq hf he, subset_convexHull ℝ _ ⟨p, hp, rfl⟩⟩
  · exact (convex_contactRegion _ _).inter (convex_convexHull ℝ _)

/-- The contact region is a union of closed faces of the native unit triangles. -/
theorem contactRegion_eq_iUnion_convexHull {f : Vertex n → ℝ}
    (hf : RhombusConcave f) (t : UnitTriangle n) :
    contactRegion f (triangleAffine f t) =
      ⋃ u : UnitTriangle n, convexHull ℝ (vertexPoint '' {p ∈ (triangleVertices u : Set (Vertex n)) |
        (triangleAffine f t).atVertex p = f p}) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    have hn : 0 < n := by
      rcases t with ⟨⟨j, i⟩, hj⟩ | ⟨⟨j, i⟩, hj⟩ <;> exact Nat.zero_lt_of_lt i.isLt
    obtain ⟨u, hu⟩ := exists_mem_convexHull_triangleRealVertices hn x hx.1.1 hx.1.2.1 hx.1.2.2
    refine ⟨u, ?_⟩
    rw [← contactRegion_inter_triangle_hull_eq_convexHull hf t u]
    exact ⟨hx, hu⟩
  · rintro ⟨u, hu⟩
    rw [← contactRegion_inter_triangle_hull_eq_convexHull hf t u] at hu
    exact hu.1

/-- The contact region is the convex hull of its lattice vertices. -/
theorem contactRegion_eq_convexHull {f : Vertex n → ℝ}
    (hf : RhombusConcave f) (t : UnitTriangle n) :
    contactRegion f (triangleAffine f t) =
      convexHull ℝ (vertexPoint '' {p : Vertex n | (triangleAffine f t).atVertex p = f p}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_contactRegion _ _))
  · rw [contactRegion_eq_iUnion_convexHull hf t]
    refine Set.iUnion_subset fun u => convexHull_mono ?_
    rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact vertexPoint_mem_contactRegion_of_eq hf hp

end QtSelection.LR.Hive.Saturation
