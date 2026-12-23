import QtSelection.LR.Hive.Saturation.Flatspace.ContactRegion

/-!
# Shared sides of hive contact regions

Distinct supporting planes that agree at two points of a line agree on
that whole line. The two contact regions then have identical slices on
the shared line and lie on opposite sides of it.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- A point of one hive contact region belongs to a second contact region
precisely when the two supporting planes agree there. -/
theorem mem_contactRegion_iff_affine_eq_atPoint {f : Vertex n → ℝ} {t u : UnitTriangle n}
    {x : ℝ × ℝ} (hx : x ∈ contactRegion f (triangleAffine f t)) :
    x ∈ contactRegion f (triangleAffine f u) ↔
      (triangleAffine f t).atPoint x = (triangleAffine f u).atPoint x := by
  constructor
  · intro hu
    exact le_antisymm (Set.mem_iInter.mp hx.2 u) (Set.mem_iInter.mp hu.2 t)
  · intro hEq
    exact ⟨hx.1, Set.mem_iInter.mpr fun v => hEq.ge.trans (Set.mem_iInter.mp hx.2 v)⟩

/-- A nonzero affine difference vanishing at two distinct points of a line
is a nonzero multiple of that line's defining equation. -/
theorem affine_difference_eq_normal_mul {a b : AffineLabel} (hab : a ≠ b)
    {p q : ℝ × ℝ} (hpq : p ≠ q) (hp : a.atPoint p = b.atPoint p)
    (hq : a.atPoint q = b.atPoint q) {c d k : ℝ} (hNormal : c ≠ 0 ∨ d ≠ 0)
    (hpLevel : c * p.1 + d * p.2 = k) (hqLevel : c * q.1 + d * q.2 = k) :
    ∃ m : ℝ, m ≠ 0 ∧ ∀ z : ℝ × ℝ,
      a.atPoint z - b.atPoint z = m * (c * z.1 + d * z.2 - k) := by
  let Δj := a.deltaJ - b.deltaJ
  let Δi := a.deltaI - b.deltaI
  have hDiff : Δj * (p.1 - q.1) + Δi * (p.2 - q.2) = 0 := by
    simp only [AffineLabel.atPoint] at hp hq
    dsimp only [Δj, Δi]
    linear_combination hp - hq
  have hLevel : c * (p.1 - q.1) + d * (p.2 - q.2) = 0 := by
    linear_combination hpLevel - hqLevel
  have hScale : ∃ m : ℝ, Δj = m * c ∧ Δi = m * d := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := hNormal.resolve_left (not_not.mpr hc)
      have hy : p.2 - q.2 = 0 := by simpa [hc, hd] using hLevel
      have hx : p.1 - q.1 ≠ 0 := fun hx =>
        hpq (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
      have hJ : Δj = 0 := by simpa [hy, hx] using hDiff
      refine ⟨Δi / d, ?_, ?_⟩
      · simp [hc, hJ]
      · field_simp
    · have hy : p.2 - q.2 ≠ 0 := by
        intro hy
        have hx : p.1 - q.1 = 0 := by simpa [hy, hc] using hLevel
        exact hpq (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
      let m := Δj / c
      have hJ : Δj = m * c := by dsimp only [m]; field_simp
      have hI : (Δi - m * d) * (p.2 - q.2) = 0 := by
        rw [hJ] at hDiff
        linear_combination hDiff - m * hLevel
      exact ⟨m, hJ, sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_right hy)⟩
  obtain ⟨m, hJ, hI⟩ := hScale
  have hJ' : a.deltaJ - b.deltaJ = m * c := hJ
  have hI' : a.deltaI - b.deltaI = m * d := hI
  have hConst : a.intercept - b.intercept = -m * k := by
    simp only [AffineLabel.atPoint] at hp
    linear_combination hp - p.1 * hJ' - p.2 * hI' - m * hpLevel
  refine ⟨m, ?_, fun z => ?_⟩
  · intro hm
    apply hab
    simp only [hm, neg_zero, zero_mul] at hJ' hI' hConst
    exact AffineLabel.ext (sub_eq_zero.mp hJ') (sub_eq_zero.mp hI') (sub_eq_zero.mp hConst)
  · simp only [AffineLabel.atPoint]
    linear_combination z.1 * hJ' + z.2 * hI' + hConst

/-- If two distinct hive supporting planes have two common contact points
on an affine line, their regions have the same entire slice on that line
and are contained in opposite closed half-planes. The coefficients
`(1,0)`, `(0,1)`, and `(-1,1)` give the three hive directions. -/
theorem contactRegions_share_full_side {f : Vertex n → ℝ} {t u : UnitTriangle n}
    (htu : triangleAffine f t ≠ triangleAffine f u)
    {p q : ℝ × ℝ} (hpq : p ≠ q)
    (hp : p ∈ contactRegion f (triangleAffine f t) ∩ contactRegion f (triangleAffine f u))
    (hq : q ∈ contactRegion f (triangleAffine f t) ∩ contactRegion f (triangleAffine f u))
    {c d k : ℝ} (hNormal : c ≠ 0 ∨ d ≠ 0)
    (hpLevel : c * p.1 + d * p.2 = k) (hqLevel : c * q.1 + d * q.2 = k) :
    contactRegion f (triangleAffine f t) ∩ {x | c * x.1 + d * x.2 = k} =
      contactRegion f (triangleAffine f u) ∩ {x | c * x.1 + d * x.2 = k} ∧
    ((contactRegion f (triangleAffine f t) ⊆ {x | c * x.1 + d * x.2 ≤ k} ∧
      contactRegion f (triangleAffine f u) ⊆ {x | k ≤ c * x.1 + d * x.2}) ∨
     (contactRegion f (triangleAffine f t) ⊆ {x | k ≤ c * x.1 + d * x.2} ∧
      contactRegion f (triangleAffine f u) ⊆ {x | c * x.1 + d * x.2 ≤ k})) := by
  obtain ⟨m, hm, hGap⟩ := affine_difference_eq_normal_mul htu hpq
    ((mem_contactRegion_iff_affine_eq_atPoint hp.1).mp hp.2)
    ((mem_contactRegion_iff_affine_eq_atPoint hq.1).mp hq.2) hNormal hpLevel hqLevel
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, he⟩
      have h := hGap x
      change c * x.1 + d * x.2 = k at he
      rw [he, sub_self, mul_zero] at h
      exact ⟨(mem_contactRegion_iff_affine_eq_atPoint hx).mpr (sub_eq_zero.mp h), he⟩
    · rintro ⟨hx, he⟩
      have h := hGap x
      change c * x.1 + d * x.2 = k at he
      rw [he, sub_self, mul_zero] at h
      exact ⟨(mem_contactRegion_iff_affine_eq_atPoint hx).mpr (sub_eq_zero.mp h).symm, he⟩
  · have hLeft x (hx : x ∈ contactRegion f (triangleAffine f t)) :
        m * (c * x.1 + d * x.2 - k) ≤ 0 := by
      rw [← hGap]
      exact sub_nonpos.mpr (Set.mem_iInter.mp hx.2 u)
    have hRight x (hx : x ∈ contactRegion f (triangleAffine f u)) :
        0 ≤ m * (c * x.1 + d * x.2 - k) := by
      rw [← hGap]
      exact sub_nonneg.mpr (Set.mem_iInter.mp hx.2 t)
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · right
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · exact le_of_not_gt fun h => (mul_pos_of_neg_of_neg hneg (sub_neg.mpr h)).not_ge (hLeft x hx)
      · exact le_of_not_gt fun h => (mul_neg_of_neg_of_pos hneg (sub_pos.mpr h)).not_ge (hRight x hx)
    · left
      exact ⟨fun x hx => sub_nonpos.mp (nonpos_of_mul_nonpos_right (hLeft x hx) hpos),
        fun x hx => sub_nonneg.mp (nonneg_of_mul_nonneg_right (hRight x hx) hpos)⟩

private theorem exists_affine_eq_at_interior_support {f : Vertex n → ℝ} {t : UnitTriangle n}
    {p : ℝ × ℝ} (hp : p ∈ contactRegion f (triangleAffine f t))
    (hInterior : 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < (n : ℝ)) {c d k : ℝ}
    (hNormal : c ≠ 0 ∨ d ≠ 0) (hLevel : c * p.1 + d * p.2 = k)
    (hSupport : ∀ x ∈ contactRegion f (triangleAffine f t), c * x.1 + d * x.2 ≤ k) :
    ∃ u : UnitTriangle n, triangleAffine f t ≠ triangleAffine f u ∧
      (triangleAffine f t).atPoint p = (triangleAffine f u).atPoint p := by
  classical
  by_contra hNo
  let g := triangleAffine f t
  let line : ℝ → ℝ × ℝ := fun s => (p.1 + s * c, p.2 + s * d)
  have hLineZero : line 0 = p := by simp [line]
  let D : Set ℝ := {s | 0 < (line s).1 ∧ (line s).1 < (line s).2 ∧ (line s).2 < (n : ℝ)}
  let U : Set ℝ := ⋂ u : {u : UnitTriangle n // g ≠ triangleAffine f u},
    {s | g.atPoint (line s) < (triangleAffine f u.val).atPoint (line s)}
  have hOpenD : IsOpen D := by
    have hJ : Continuous fun s => (line s).1 := by dsimp [line]; fun_prop
    have hI : Continuous fun s => (line s).2 := by dsimp [line]; fun_prop
    exact (isOpen_lt continuous_const hJ).inter ((isOpen_lt hJ hI).inter (isOpen_lt hI continuous_const))
  have hOpenU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro u
    apply isOpen_lt <;> simp only [AffineLabel.atPoint, line] <;> fun_prop
  have hZeroD : 0 ∈ D := by
    simpa only [D, Set.mem_ofPred_eq, hLineZero] using hInterior
  have hZeroU : 0 ∈ U := by
    refine Set.mem_iInter.mpr fun u => ?_
    simp only [Set.mem_ofPred_eq, hLineZero]
    exact (Set.mem_iInter.mp hp.2 u.val).lt_of_ne (fun he => hNo ⟨u.val, u.property, he⟩)
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hOpenD.inter hOpenU) 0 ⟨hZeroD, hZeroU⟩
  have hrHalf : 0 < r / 2 := by positivity
  have hStep : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrHalf]
    linarith
  obtain ⟨hD, hU⟩ := hBall hStep
  change 0 < (line (r / 2)).1 ∧ (line (r / 2)).1 < (line (r / 2)).2 ∧
    (line (r / 2)).2 < (n : ℝ) at hD
  have hMem : line (r / 2) ∈ contactRegion f g := by
    refine ⟨⟨hD.1.le, hD.2.1.le, hD.2.2.le⟩, Set.mem_iInter.mpr fun u => ?_⟩
    change g.atPoint (line (r / 2)) ≤ (triangleAffine f u).atPoint (line (r / 2))
    by_cases hu : g = triangleAffine f u
    · rw [← hu]
    · exact le_of_lt (Set.mem_iInter.mp hU ⟨u, hu⟩)
  have hNorm : 0 < c * c + d * d := by
    rcases hNormal with hc | hd
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hc) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hd)
  have hAt : c * (line (r / 2)).1 + d * (line (r / 2)).2 = k + (r / 2) * (c * c + d * d) := by
    simp only [line]
    linear_combination hLevel
  have hBeyond : k < c * (line (r / 2)).1 + d * (line (r / 2)).2 := by
    rw [hAt]
    exact lt_add_of_pos_right _ (mul_pos hrHalf hNorm)
  exact hBeyond.not_ge (hSupport _ hMem)

/-- A supporting side whose midpoint is inside the large
triangle has a different supporting plane on its other side. Both endpoints
belong to the second contact region, so the entire level slice is shared. -/
theorem exists_contactRegion_neighbor_of_side {f : Vertex n → ℝ} {t : UnitTriangle n}
    {p q : ℝ × ℝ} (hp : p ∈ contactRegion f (triangleAffine f t))
    (hq : q ∈ contactRegion f (triangleAffine f t)) {c d k : ℝ}
    (hNormal : c ≠ 0 ∨ d ≠ 0)
    (hpLevel : c * p.1 + d * p.2 = k) (hqLevel : c * q.1 + d * q.2 = k)
    (hSupport : ∀ x ∈ contactRegion f (triangleAffine f t), c * x.1 + d * x.2 ≤ k)
    (hMid : 0 < p.1 + q.1 ∧ p.1 + q.1 < p.2 + q.2 ∧ p.2 + q.2 < 2 * (n : ℝ)) :
    ∃ u : UnitTriangle n, triangleAffine f t ≠ triangleAffine f u ∧
      p ∈ contactRegion f (triangleAffine f u) ∧ q ∈ contactRegion f (triangleAffine f u) := by
  let x : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  have hx : x ∈ contactRegion f (triangleAffine f t) := by
    have h : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = x := by
      apply Prod.ext
      · change (1 / 2 : ℝ) * p.1 + (1 / 2 : ℝ) * q.1 = (p.1 + q.1) / 2
        ring
      · change (1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) * q.2 = (p.2 + q.2) / 2
        ring
    rw [← h]
    exact convex_contactRegion f _ hp hq (by norm_num) (by norm_num) (by norm_num)
  have hxInt : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < (n : ℝ) := by
    obtain ⟨ha, hb, hc⟩ := hMid
    dsimp only [x]
    exact ⟨by linarith only [ha], by linarith only [hb], by linarith only [hc]⟩
  have hxLevel : c * x.1 + d * x.2 = k := by
    dsimp only [x]
    linear_combination (hpLevel + hqLevel) / 2
  obtain ⟨u, hu, hEq⟩ := exists_affine_eq_at_interior_support hx hxInt hNormal hxLevel hSupport
  have hEval (a : AffineLabel) : a.atPoint x = (a.atPoint p + a.atPoint q) / 2 := by
    simp only [x, AffineLabel.atPoint]
    ring
  rw [hEval, hEval] at hEq
  have hP := Set.mem_iInter.mp hp.2 u
  have hQ := Set.mem_iInter.mp hq.2 u
  change (triangleAffine f t).atPoint p ≤ (triangleAffine f u).atPoint p at hP
  change (triangleAffine f t).atPoint q ≤ (triangleAffine f u).atPoint q at hQ
  refine ⟨u, hu, (mem_contactRegion_iff_affine_eq_atPoint hp).mpr ?_,
    (mem_contactRegion_iff_affine_eq_atPoint hq).mpr ?_⟩
  · linarith only [hEq, hP, hQ]
  · linarith only [hEq, hP, hQ]

end QtSelection.LR.Hive.Saturation
