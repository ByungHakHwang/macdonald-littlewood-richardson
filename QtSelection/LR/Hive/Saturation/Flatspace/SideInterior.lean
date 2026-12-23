import QtSelection.LR.Hive.Saturation.Flatspace.ContactSlabs
import QtSelection.LR.Hive.Saturation.Flatspace.SharedSides

/-!
# Active supporting planes inside hive patches and sides

In the interior of a contact region its affine function is the only
active one. At a strict convex combination of the endpoints of a
shared side there are at most two distinct active affine functions.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

private theorem not_mem_interior_of_support {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} {c d k : ℝ}
    (hNormal : c ≠ 0 ∨ d ≠ 0) (hLevel : c * p.1 + d * p.2 = k)
    (hSupport : ∀ x ∈ S, c * x.1 + d * x.2 ≤ k) : p ∉ interior S := by
  intro hp
  let line : ℝ → ℝ × ℝ := fun s => (p.1 + s * c, p.2 + s * d)
  have hCont : Continuous line := by dsimp [line]; fun_prop
  have hOpen : IsOpen (line ⁻¹' interior S) := isOpen_interior.preimage hCont
  have hZero : 0 ∈ line ⁻¹' interior S := by simpa [line] using hp
  obtain ⟨r, hr, hSub⟩ := Metric.isOpen_iff.mp hOpen 0 hZero
  have hHalf : 0 < r / 2 := by positivity
  have hStep : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hHalf]
    linarith
  have hAt : c * (line (r / 2)).1 + d * (line (r / 2)).2 =
      k + (r / 2) * (c * c + d * d) := by
    dsimp only [line]
    linear_combination hLevel
  have hNorm : 0 < c * c + d * d := by
    rcases hNormal with hc | hd
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hc) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hd)
  have hBeyond : k < c * (line (r / 2)).1 + d * (line (r / 2)).2 := by
    rw [hAt]
    exact lt_add_of_pos_right _ (mul_pos hHalf hNorm)
  exact hBeyond.not_ge (hSupport _ (interior_subset (hSub hStep)))

/-- Every active triangle affine function at an interior point of a contact
region agrees with that region's affine function. -/
theorem triangleAffine_eq_of_mem_interior_contactRegion {f : Vertex n → ℝ} {t u : UnitTriangle n}
    {x : ℝ × ℝ} (hx : x ∈ interior (contactRegion f (triangleAffine f t)))
    (hu : x ∈ contactRegion f (triangleAffine f u)) :
    triangleAffine f u = triangleAffine f t := by
  let a := triangleAffine f t
  let b := triangleAffine f u
  let c := a.deltaJ - b.deltaJ
  let d := a.deltaI - b.deltaI
  let k := b.intercept - a.intercept
  have hExpand (y : ℝ × ℝ) : c * y.1 + d * y.2 - k = a.atPoint y - b.atPoint y := by
    dsimp only [a, b, c, d, k, AffineLabel.atPoint]
    ring
  have hSide : ∀ y ∈ contactRegion f a, c * y.1 + d * y.2 ≤ k := by
    intro y hy
    apply sub_nonpos.mp
    rw [hExpand]
    exact sub_nonpos.mpr (Set.mem_iInter.mp hy.2 u)
  have hEq := (mem_contactRegion_iff_affine_eq_atPoint (interior_subset hx)).mp hu
  have hLevel : c * x.1 + d * x.2 = k := by rw [← sub_eq_zero, hExpand, hEq, sub_self]
  have hN : ¬ (c ≠ 0 ∨ d ≠ 0) := fun h => not_mem_interior_of_support h hLevel hSide hx
  have hc : c = 0 := by by_contra h; exact hN (Or.inl h)
  have hd : d = 0 := by by_contra h; exact hN (Or.inr h)
  have hk : k = 0 := by simpa only [hc, hd, zero_mul, zero_add] using hLevel.symm
  exact AffineLabel.ext (sub_eq_zero.mp hc).symm (sub_eq_zero.mp hd).symm (sub_eq_zero.mp hk)

private theorem exists_contact_point_off_line {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (t : UnitTriangle n) {c d k : ℝ} (hNormal : c ≠ 0 ∨ d ≠ 0) :
    ∃ x ∈ contactRegion f (triangleAffine f t), c * x.1 + d * x.2 ≠ k := by
  by_contra h
  let g : AffineLabel := ⟨c, d, -k⟩
  let O : AffineLabel := ⟨0, 0, 0⟩
  have hGO : g = O := by
    apply affineLabel_eq_of_eq_on_triangleVertices t
    intro p hp
    have hpC := vertexPoint_mem_contactRegion_of_eq hf (triangleAffine_atVertex f t hp)
    have he : c * (vertexPoint p).1 + d * (vertexPoint p).2 = k := by
      by_contra hn
      exact h ⟨vertexPoint p, hpC, hn⟩
    rw [← g.atPoint_vertexPoint p, ← O.atPoint_vertexPoint p]
    simp only [g, O, AffineLabel.atPoint, zero_mul, zero_add, he, add_neg_cancel]
  exact hNormal.elim (fun hc => hc (congrArg AffineLabel.deltaJ hGO))
    (fun hd => hd (congrArg AffineLabel.deltaI hGO))

/-- A second plane that is active strictly between two points of a contact
region is also active at both endpoints. -/
theorem endpoints_mem_contactRegion_of_active_between {f : Vertex n → ℝ} {t u : UnitTriangle n}
    {p q : ℝ × ℝ} (hp : p ∈ contactRegion f (triangleAffine f t))
    (hq : q ∈ contactRegion f (triangleAffine f t))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1)
    (hx : r • p + s • q ∈ contactRegion f (triangleAffine f u)) :
    p ∈ contactRegion f (triangleAffine f u) ∧ q ∈ contactRegion f (triangleAffine f u) := by
  have hx' := convex_contactRegion f (triangleAffine f t) hp hq hr.le hs.le hrs
  have hEq := (mem_contactRegion_iff_affine_eq_atPoint hx').mp hx
  rw [AffineLabel.atPoint_combo _ p q hrs, AffineLabel.atPoint_combo _ p q hrs] at hEq
  have hp' : (triangleAffine f t).atPoint p ≤ (triangleAffine f u).atPoint p := Set.mem_iInter.mp hp.2 u
  have hq' : (triangleAffine f t).atPoint q ≤ (triangleAffine f u).atPoint q := Set.mem_iInter.mp hq.2 u
  refine ⟨(mem_contactRegion_iff_affine_eq_atPoint hp).mpr (le_antisymm hp' ?_),
    (mem_contactRegion_iff_affine_eq_atPoint hq).mpr (le_antisymm hq' ?_)⟩
  · exact le_of_not_gt fun h => (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hr)
      (mul_le_mul_of_nonneg_left hq' hs.le)).ne hEq
  · exact le_of_not_gt fun h => (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp' hr.le)
      (mul_lt_mul_of_pos_left h hs)).ne hEq

private theorem scale_eq_of_positive_cross_comparisons {a b x y z : ℝ}
    (ha : a * z < 0) (hb : b * z < 0) (hx : 0 < a * x) (hy : 0 < b * y)
    (hX : b * x ≤ a * x) (hY : a * y ≤ b * y) : a = b := by
  rcases mul_neg_iff.mp ha with ⟨ha', hz⟩ | ⟨ha', hz⟩
  · have hb' : 0 < b := ((mul_neg_iff.mp hb).resolve_right fun h => hz.not_gt h.2).1
    have hx' : 0 < x := ((mul_pos_iff.mp hx).resolve_right fun h => ha'.not_gt h.1).2
    have hy' : 0 < y := ((mul_pos_iff.mp hy).resolve_right fun h => hb'.not_gt h.1).2
    exact le_antisymm (le_of_mul_le_mul_right hY hy') (le_of_mul_le_mul_right hX hx')
  · have hb' : b < 0 := ((mul_neg_iff.mp hb).resolve_left fun h => hz.not_gt h.2).1
    have hx' : x < 0 := ((mul_pos_iff.mp hx).resolve_left fun h => ha'.not_gt h.1).2
    have hy' : y < 0 := ((mul_pos_iff.mp hy).resolve_left fun h => hb'.not_gt h.1).2
    exact le_antisymm
      (le_of_not_gt fun h => (mul_lt_mul_of_neg_right h hx').not_ge hX)
      (le_of_not_gt fun h => (mul_lt_mul_of_neg_right h hy').not_ge hY)

/-- Along the relative interior of a shared positive-length side, the two
incident contact regions account for every active triangle affine function. -/
theorem triangleAffine_eq_or_eq_of_active_on_shared_side {f : Vertex n → ℝ} (hf : RhombusConcave f)
    {t u v : UnitTriangle n} (htu : triangleAffine f t ≠ triangleAffine f u)
    {p q : ℝ × ℝ} (hpq : p ≠ q)
    (hp : p ∈ contactRegion f (triangleAffine f t))
    (hq : q ∈ contactRegion f (triangleAffine f t))
    {c d k : ℝ} (hNormal : c ≠ 0 ∨ d ≠ 0)
    (hpLevel : c * p.1 + d * p.2 = k) (hqLevel : c * q.1 + d * q.2 = k)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1)
    (hu : r • p + s • q ∈ contactRegion f (triangleAffine f u))
    (hv : r • p + s • q ∈ contactRegion f (triangleAffine f v)) :
    triangleAffine f v = triangleAffine f t ∨ triangleAffine f v = triangleAffine f u := by
  by_cases htv : triangleAffine f t = triangleAffine f v
  · exact Or.inl htv.symm
  right
  obtain ⟨hpu, hqu⟩ := endpoints_mem_contactRegion_of_active_between hp hq hr hs hrs hu
  obtain ⟨hpv, hqv⟩ := endpoints_mem_contactRegion_of_active_between hp hq hr hs hrs hv
  obtain ⟨a, ha, hGapA⟩ := affine_difference_eq_normal_mul htu hpq
    ((mem_contactRegion_iff_affine_eq_atPoint hp).mp hpu)
    ((mem_contactRegion_iff_affine_eq_atPoint hq).mp hqu) hNormal hpLevel hqLevel
  obtain ⟨b, hb, hGapB⟩ := affine_difference_eq_normal_mul htv hpq
    ((mem_contactRegion_iff_affine_eq_atPoint hp).mp hpv)
    ((mem_contactRegion_iff_affine_eq_atPoint hq).mp hqv) hNormal hpLevel hqLevel
  obtain ⟨z, hz, hz'⟩ := exists_contact_point_off_line hf t hNormal
  obtain ⟨x, hx, hx'⟩ := exists_contact_point_off_line hf u hNormal
  obtain ⟨y, hy, hy'⟩ := exists_contact_point_off_line hf v hNormal
  let L := fun w : ℝ × ℝ => c * w.1 + d * w.2 - k
  have hza : a * L z < 0 := by
    apply lt_of_le_of_ne _ (mul_ne_zero ha (sub_ne_zero.mpr hz'))
    rw [← hGapA]
    exact sub_nonpos.mpr (Set.mem_iInter.mp hz.2 u)
  have hzb : b * L z < 0 := by
    apply lt_of_le_of_ne _ (mul_ne_zero hb (sub_ne_zero.mpr hz'))
    rw [← hGapB]
    exact sub_nonpos.mpr (Set.mem_iInter.mp hz.2 v)
  have hxa : 0 < a * L x := by
    apply lt_of_le_of_ne _ (Ne.symm (mul_ne_zero ha (sub_ne_zero.mpr hx')))
    rw [← hGapA]
    exact sub_nonneg.mpr (Set.mem_iInter.mp hx.2 t)
  have hyb : 0 < b * L y := by
    apply lt_of_le_of_ne _ (Ne.symm (mul_ne_zero hb (sub_ne_zero.mpr hy')))
    rw [← hGapB]
    exact sub_nonneg.mpr (Set.mem_iInter.mp hy.2 t)
  have hX : b * L x ≤ a * L x := by
    rw [← hGapA, ← hGapB]
    exact sub_le_sub_left (Set.mem_iInter.mp hx.2 v) _
  have hY : a * L y ≤ b * L y := by
    rw [← hGapA, ← hGapB]
    exact sub_le_sub_left (Set.mem_iInter.mp hy.2 u) _
  have hScale := scale_eq_of_positive_cross_comparisons hza hzb hxa hyb hX hY
  apply affineLabel_eq_of_eq_on_triangleVertices t
  intro w _
  rw [← AffineLabel.atPoint_vertexPoint _ w, ← AffineLabel.atPoint_vertexPoint _ w]
  have hA := hGapA (vertexPoint w)
  have hB := hGapB (vertexPoint w)
  rw [hScale] at hA
  linarith only [hA, hB]

end QtSelection.LR.Hive.Saturation
