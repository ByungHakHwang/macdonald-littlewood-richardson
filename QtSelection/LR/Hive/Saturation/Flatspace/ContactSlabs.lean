import QtSelection.LR.Hive.Saturation.Flatspace.ContactRegion
import QtSelection.LR.Hive.Saturation.Flatspace.FacetInterior
import QtSelection.LR.Hive.Saturation.Flatspace.PolygonSides

/-!
# The six supporting bounds of a hive contact region

A defining halfspace of the contact region is essential only if part of
its bounding line lies in the region. A point on that line away from the
lattice vertices lies in a unit-triangle face. At least two vertices of the
face lie on the line, so the halfspace bounds one of the three lattice
coordinates.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- The real polygon defined by the six integer supporting bounds. -/
def HexagonalRegion.realClosed (H : HexagonalRegion) (x : ℝ × ℝ) : Prop :=
  (H.minJ : ℝ) ≤ x.1 ∧ x.1 ≤ (H.maxJ : ℝ) ∧
    (H.minI : ℝ) ≤ x.2 ∧ x.2 ≤ (H.maxI : ℝ) ∧
    (H.minD : ℝ) ≤ x.2 - x.1 ∧ x.2 - x.1 ≤ (H.maxD : ℝ)

@[simp] theorem HexagonalRegion.realClosed_vertexPoint (H : HexagonalRegion) (p : Vertex n) :
    H.realClosed (vertexPoint p) ↔ H.Closed (coordJ p) (coordI p) := by
  simp only [realClosed, Closed, vertexPoint]
  norm_cast

private def coordinate (k : Fin 3) (x : ℝ × ℝ) : ℝ :=
  if k = 0 then x.1 else if k = 1 then x.2 else x.2 - x.1

private def latticeCoordinate (k : Fin 3) (p : Vertex n) : ℤ :=
  if k = 0 then coordJ p else if k = 1 then coordI p else coordI p - coordJ p

private theorem cast_latticeCoordinate (k : Fin 3) (p : Vertex n) :
    (latticeCoordinate k p : ℝ) = coordinate k (vertexPoint p) := by
  fin_cases k <;> simp [latticeCoordinate, coordinate, vertexPoint]

private theorem coordinate_combo (k : Fin 3) (x y : ℝ × ℝ) (r s : ℝ) :
    coordinate k (r • x + s • y) = r * coordinate k x + s * coordinate k y := by
  fin_cases k <;> simp [coordinate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem convex_coordinate_bounds (lo hi : Fin 3 → ℤ) :
    Convex ℝ {x : ℝ × ℝ | ∀ k, (lo k : ℝ) ≤ coordinate k x ∧ coordinate k x ≤ (hi k : ℝ)} := by
  intro x hx y hy r s hr hs hSum k
  rw [coordinate_combo]
  refine ⟨?_, ?_⟩
  · calc
      (lo k : ℝ) = r * (lo k : ℝ) + s * (lo k : ℝ) := by rw [← add_mul, hSum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx k).1 hr)
        (mul_le_mul_of_nonneg_left (hy k).1 hs)
  · calc
      _ ≤ r * (hi k : ℝ) + s * (hi k : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k).2 hr) (mul_le_mul_of_nonneg_left (hy k).2 hs)
      _ = _ := by rw [← add_mul, hSum, one_mul]

private theorem exists_meshVertices (u : UnitTriangle n) :
    ∃ j i : ℝ, ∃ up : Bool, triangleRealVertices u =
      {(j, i), (if up then (j, i + 1) else (j + 1, i)), (j + 1, i + 1)} := by
  rcases u with ⟨⟨j, i⟩, hj⟩ | ⟨⟨j, i⟩, hj⟩
  · exact ⟨j.val, i.val, true, triangleRealVertices_up j i hj⟩
  · exact ⟨j.val, i.val, false, triangleRealVertices_down j i hj⟩

/-- The three labels of a native unit triangle determine an affine function. -/
theorem affineLabel_eq_of_eq_on_triangleVertices (t : UnitTriangle n) {a b : AffineLabel}
    (h : ∀ p ∈ triangleVertices t, a.atVertex p = b.atVertex p) : a = b := by
  have hReal : ∀ x ∈ triangleRealVertices t, a.atPoint x = b.atPoint x := by
    rintro _ ⟨p, hp, rfl⟩
    exact h p hp
  obtain ⟨j, i, up, hTri⟩ := exists_meshVertices t
  have h₀ := hReal (j, i) (hTri ▸ Set.mem_insert _ _)
  have h₁ := hReal (if up then (j, i + 1) else (j + 1, i))
    (hTri ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h₂ := hReal (j + 1, i + 1)
    (hTri ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hGrad : a.deltaJ = b.deltaJ ∧ a.deltaI = b.deltaI := by
    cases up <;> simp [AffineLabel.atPoint] at h₀ h₁ h₂
    · exact ⟨by linear_combination h₁ - h₀, by linear_combination h₂ - h₁⟩
    · exact ⟨by linear_combination h₂ - h₁, by linear_combination h₁ - h₀⟩
  apply AffineLabel.ext hGrad.1 hGrad.2
  simp only [AffineLabel.atPoint, hGrad.1, hGrad.2] at h₀
  linarith only [h₀]

theorem triangleAffine_eq_iff_vertexLabels (f : Vertex n → ℝ) (t : UnitTriangle n) (a : AffineLabel) :
    triangleAffine f t = a ↔ ∀ p ∈ triangleVertices t, a.atVertex p = f p := by
  refine ⟨fun heq p hp => heq ▸ triangleAffine_atVertex f t hp, fun h => ?_⟩
  exact affineLabel_eq_of_eq_on_triangleVertices t fun p hp =>
    (triangleAffine_atVertex f t hp).trans (h p hp).symm

private theorem cut_has_coordinate {u : UnitTriangle n} {p q : ℝ × ℝ}
    (hp : p ∈ triangleRealVertices u) (hq : q ∈ triangleRealVertices u) (hpq : p ≠ q)
    (g : AffineLabel) (hP : g.atPoint p = 0) (hQ : g.atPoint q = 0) :
    ∃ k : Fin 3, ∃ m : ℝ, ∀ x : ℝ × ℝ,
      g.atPoint x = m * (coordinate k x - coordinate k p) := by
  have hAxis : g.deltaI = 0 ∨ g.deltaJ = 0 ∨ g.deltaJ + g.deltaI = 0 := by
    obtain ⟨j, i, up, hTri⟩ := exists_meshVertices u
    cases up <;>
      simp [hTri, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq <;>
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      simp only [AffineLabel.atPoint] at hP hQ <;>
      first
      | exact (hpq rfl).elim
      | exact Or.inl (by first | linear_combination hP - hQ | linear_combination hQ - hP)
      | exact Or.inr (Or.inl (by first | linear_combination hP - hQ | linear_combination hQ - hP))
      | exact Or.inr (Or.inr (by first | linear_combination hP - hQ | linear_combination hQ - hP))
  rcases hAxis with hI | hJ | hD
  · refine ⟨0, g.deltaJ, fun x => ?_⟩
    simp [AffineLabel.atPoint, coordinate, hI] at hP ⊢
    linear_combination hP
  · refine ⟨1, g.deltaI, fun x => ?_⟩
    simp [AffineLabel.atPoint, coordinate, hJ] at hP ⊢
    linear_combination hP
  · refine ⟨2, g.deltaI, fun x => ?_⟩
    simp [AffineLabel.atPoint, coordinate] at hP ⊢
    linear_combination hP + (x.1 - p.1) * hD

private theorem exists_strict_triangle_anchor (t : UnitTriangle n) :
    ∃ c : ℝ × ℝ, ∀ g : AffineLabel,
      (∀ x ∈ triangleRealVertices t, g.atPoint x ≤ 0) →
      (∃ q, 0 < g.atPoint q) → g.atPoint c < 0 := by
  obtain ⟨j, i, up, hTri⟩ := exists_meshVertices t
  let p₀ : ℝ × ℝ := (j, i)
  let p₁ : ℝ × ℝ := if up then (j, i + 1) else (j + 1, i)
  let p₂ : ℝ × ℝ := (j + 1, i + 1)
  let c : ℝ × ℝ := ((p₀.1 + p₁.1 + p₂.1) / 3, (p₀.2 + p₁.2 + p₂.2) / 3)
  refine ⟨c, fun g h ⟨q, hq⟩ => ?_⟩
  have h₀ : g.atPoint p₀ ≤ 0 := h _ (hTri ▸ Set.mem_insert _ _)
  have h₁ : g.atPoint p₁ ≤ 0 := h _ (hTri ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h₂ : g.atPoint p₂ ≤ 0 := h _ (hTri ▸ Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hAvg : g.atPoint c = (g.atPoint p₀ + g.atPoint p₁ + g.atPoint p₂) / 3 := by
    dsimp only [c, AffineLabel.atPoint]
    ring
  by_contra! hc
  have hEq₀ : g.atPoint p₀ = 0 := by linarith only [h₀, h₁, h₂, hAvg, hc]
  have hEq₁ : g.atPoint p₁ = 0 := by linarith only [h₀, h₁, h₂, hAvg, hc]
  have hEq₂ : g.atPoint p₂ = 0 := by linarith only [h₀, h₁, h₂, hAvg, hc]
  have hGrad : g.deltaJ = 0 ∧ g.deltaI = 0 := by
    cases up <;> simp [p₀, p₁, p₂, AffineLabel.atPoint] at hEq₀ hEq₁ hEq₂
    · exact ⟨by linear_combination hEq₁ - hEq₀, by linear_combination hEq₂ - hEq₁⟩
    · exact ⟨by linear_combination hEq₂ - hEq₁, by linear_combination hEq₁ - hEq₀⟩
  simp only [p₀, AffineLabel.atPoint, hGrad.1, hGrad.2, zero_mul, zero_add] at hEq₀ hq
  exact (hEq₀.not_gt hq)

private theorem exists_irredundant_cuts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → AffineLabel) :
    ∃ s : Finset ι, (∀ x, (∀ i ∈ s, (g i).atPoint x ≤ 0) ↔ (∀ i, (g i).atPoint x ≤ 0)) ∧
      ∀ i ∈ s, ∃ q, 0 < (g i).atPoint q ∧ ∀ j ∈ s, j ≠ i → (g j).atPoint q ≤ 0 := by
  classical
  let good : Finset (Finset ι) := Finset.univ.powerset.filter fun s =>
    ∀ x, (∀ i ∈ s, (g i).atPoint x ≤ 0) ↔ (∀ i, (g i).atPoint x ≤ 0)
  have hGood : good.Nonempty := ⟨Finset.univ, by simp [good]⟩
  obtain ⟨s, hsGood, hsMin⟩ := Finset.exists_min_image good Finset.card hGood
  have hs := (Finset.mem_filter.mp hsGood).2
  refine ⟨s, hs, fun i hi => ?_⟩
  have hNE : ¬ ∀ x, (∀ j ∈ s.erase i, (g j).atPoint x ≤ 0) → ∀ j ∈ s, (g j).atPoint x ≤ 0 := by
    intro h
    have hSmall : s.erase i ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun x =>
        ⟨fun hx => (hs x).mp (h x hx), fun hx j _ => hx j⟩⟩
    exact (Finset.card_erase_lt_of_mem hi).not_ge (hsMin _ hSmall)
  push Not at hNE
  obtain ⟨q, hExcept, j, hj, hBad⟩ := hNE
  have hEq : j = i := by
    by_contra hNe
    exact hBad.not_ge (hExcept _ (Finset.mem_erase.mpr ⟨hNe, hj⟩))
  subst j
  exact ⟨q, hBad, fun j hj hji => hExcept j (Finset.mem_erase.mpr ⟨hji, hj⟩)⟩

private def contactCut (f : Vertex n → ℝ) (t : UnitTriangle n) :
    UnitTriangle n ⊕ Fin 3 → AffineLabel
  | .inl u =>
    ⟨(triangleAffine f t).deltaJ - (triangleAffine f u).deltaJ,
      (triangleAffine f t).deltaI - (triangleAffine f u).deltaI,
      (triangleAffine f t).intercept - (triangleAffine f u).intercept⟩
  | .inr k => if k = 0 then ⟨-1, 0, 0⟩ else if k = 1 then ⟨1, -1, 0⟩ else ⟨0, 1, -n⟩

private theorem mem_contactRegion_iff_contactCut (f : Vertex n → ℝ) (t : UnitTriangle n)
    (x : ℝ × ℝ) :
    x ∈ contactRegion f (triangleAffine f t) ↔
      ∀ k, (contactCut f t k).atPoint x ≤ 0 := by
  have hTri (u : UnitTriangle n) :
      (contactCut f t (.inl u)).atPoint x =
        (triangleAffine f t).atPoint x - (triangleAffine f u).atPoint x := by
    simp [contactCut, AffineLabel.atPoint]
    ring
  have h0 : (contactCut f t (.inr 0)).atPoint x = -x.1 := by
    simp [contactCut, AffineLabel.atPoint]
  have h1 : (contactCut f t (.inr 1)).atPoint x = x.1 - x.2 := by
    simp [contactCut, AffineLabel.atPoint, sub_eq_add_neg]
  have h2 : (contactCut f t (.inr 2)).atPoint x = x.2 - n := by
    simp [contactCut, AffineLabel.atPoint, sub_eq_add_neg]
  constructor
  · rintro ⟨⟨hx₀, hx₁, hx₂⟩, hTriAll⟩ (u | k)
    · rw [hTri]
      exact sub_nonpos.mpr (Set.mem_iInter.mp hTriAll u)
    · fin_cases k
      · exact h0 ▸ neg_nonpos.mpr hx₀
      · exact h1 ▸ sub_nonpos.mpr hx₁
      · exact h2 ▸ sub_nonpos.mpr hx₂
  · intro h
    refine ⟨⟨neg_nonpos.mp (h0 ▸ h (.inr 0)), sub_nonpos.mp (h1 ▸ h (.inr 1)),
      sub_nonpos.mp (h2 ▸ h (.inr 2))⟩, Set.mem_iInter.mpr fun u => ?_⟩
    exact sub_nonpos.mp (hTri u ▸ h (.inl u))

private theorem exists_triangle_edge_on_cut {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (t : UnitTriangle n) (g : AffineLabel)
    (hLe : ∀ x ∈ contactRegion f (triangleAffine f t), g.atPoint x ≤ 0)
    {x : ℝ × ℝ} (hx : x ∈ contactRegion f (triangleAffine f t))
    (hGrid : x ∉ Set.range (vertexPoint (n := n))) (hEq : g.atPoint x = 0) :
    ∃ (u : UnitTriangle n) (p q : ℝ × ℝ), p ∈ triangleRealVertices u ∧
      q ∈ triangleRealVertices u ∧ p ≠ q ∧ g.atPoint p = 0 ∧ g.atPoint q = 0 := by
  rw [contactRegion_eq_iUnion_convexHull hf t] at hx
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hx
  let S : Set (ℝ × ℝ) := vertexPoint '' {p ∈ (triangleVertices u : Set (Vertex n)) |
    (triangleAffine f t).atVertex p = f p}
  let O : AffineLabel := ⟨0, 0, 0⟩
  have hO (y : ℝ × ℝ) : O.atPoint y = 0 := by simp [O, AffineLabel.atPoint]
  have hS : ∀ y ∈ S, g.atPoint y ≤ O.atPoint y := by
    rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
    rw [hO]
    exact hLe _ (vertexPoint_mem_contactRegion_of_eq hf hp)
  let A : Set (ℝ × ℝ) := {y ∈ S | g.atPoint y = O.atPoint y}
  have hA : x ∈ convexHull ℝ A :=
    mem_convexHull_affine_equality hS hu (by rw [hO, hEq])
  obtain ⟨p, hp⟩ := convexHull_nonempty_iff.mp ⟨x, hA⟩
  have hASub : ¬ A ⊆ {p} := by
    intro hSub
    have hX := convexHull_mono hSub hA
    rw [convexHull_singleton] at hX
    obtain ⟨r, _, hr⟩ := hp.1
    exact hGrid ⟨r, hr.trans (Set.mem_singleton_iff.mp hX).symm⟩
  obtain ⟨q, hq, hpq⟩ := Set.not_subset.mp hASub
  have hTri : A ⊆ triangleRealVertices u := by
    rintro _ ⟨⟨r, ⟨hr, _⟩, rfl⟩, _⟩
    exact ⟨r, hr, rfl⟩
  exact ⟨u, p, q, hTri hp, hTri hq, Ne.symm (Set.mem_singleton_iff.not.mp hpq),
    hp.2.trans (hO p), hq.2.trans (hO q)⟩

/-- Every hive contact region is the intersection of the six coordinate
bounds given by its lattice vertices. Some of those bounds may be redundant. -/
theorem exists_contactRegion_eq_realClosed {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (t : UnitTriangle n) :
    ∃ H : HexagonalRegion, H.InsideTriangle n ∧ H.TightBounds ∧ ∀ x : ℝ × ℝ,
      x ∈ contactRegion f (triangleAffine f t) ↔ H.realClosed x := by
  classical
  let C := contactRegion f (triangleAffine f t)
  let S : Finset (Vertex n) := Finset.univ.filter fun p => (triangleAffine f t).atVertex p = f p
  have hSC (p : Vertex n) : p ∈ S ↔ vertexPoint p ∈ C :=
    (Finset.mem_filter_univ _).trans (vertexPoint_mem_contactRegion_iff hf t p).symm
  have hS : S.Nonempty := by
    obtain ⟨j, i, up, ht⟩ := exists_meshVertices t
    have h : (j, i) ∈ triangleRealVertices t := ht ▸ Set.mem_insert _ _
    obtain ⟨p, hp, _⟩ := h
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, triangleAffine_atVertex f t hp⟩⟩
  choose l hl hMin using fun k : Fin 3 => Finset.exists_min_image S (latticeCoordinate k) hS
  choose u hu hMax using fun k : Fin 3 => Finset.exists_max_image S (latticeCoordinate k) hS
  let lo := fun k => latticeCoordinate k (l k)
  let hi := fun k => latticeCoordinate k (u k)
  let B : Set (ℝ × ℝ) := {x | ∀ k, (lo k : ℝ) ≤ coordinate k x ∧ coordinate k x ≤ (hi k : ℝ)}
  have hCB : C ⊆ B := by
    dsimp only [C]
    rw [contactRegion_eq_convexHull hf t]
    refine convexHull_min ?_ (convex_coordinate_bounds lo hi)
    rintro _ ⟨p, hp, rfl⟩ k
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    simpa only [lo, hi, ← cast_latticeCoordinate, Int.cast_le] using ⟨hMin k p hpS, hMax k p hpS⟩
  let g := contactCut f t
  obtain ⟨cuts, hCuts, hEssential⟩ := exists_irredundant_cuts g
  have hCut (x : ℝ × ℝ) : x ∈ C ↔ ∀ k ∈ cuts, (g k).atPoint x ≤ 0 :=
    (mem_contactRegion_iff_contactCut f t x).trans (hCuts x).symm
  obtain ⟨c, hc⟩ := exists_strict_triangle_anchor t
  have hcStrict (k) (hk : k ∈ cuts) : (g k).atPoint c < 0 := by
    obtain ⟨q, hq, _⟩ := hEssential k hk
    exact hc (g k) (fun x hx =>
      (hCut x).mp (convexHull_triangleRealVertices_subset_contactRegion hf t
        (subset_convexHull ℝ _ hx)) k hk) ⟨q, hq⟩
  have hBC : B ⊆ C := by
    intro y hy
    apply (hCut y).mpr
    intro k hk
    obtain ⟨q, hBad, hOther⟩ := hEssential k hk
    obtain ⟨x, hGrid, hOn, hStrict⟩ := exists_facet_point_avoiding_finite cuts hk
      (fun i => (g i).deltaJ) (fun i => (g i).deltaI) (fun i => (g i).intercept)
      c q hcStrict hOther hBad (Set.finite_range (vertexPoint (n := n)))
    have hx : x ∈ C := (hCut x).mpr fun j hj => by
      by_cases he : j = k
      · subst j
        exact hOn.le
      · exact (hStrict j hj he).le
    obtain ⟨w, p, r, hp, hr, hpr, hP, hR⟩ := exists_triangle_edge_on_cut hf t (g k)
      (fun x hx => (hCut x).mp hx k hk) hx hGrid hOn
    obtain ⟨i, m, hm⟩ := cut_has_coordinate hp hr hpr (g k) hP hR
    rw [hm]
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · have hLeft := (hCut _).mp ((hSC (l i)).mp (hl i)) k hk
      rw [hm] at hLeft
      have h : coordinate i p ≤ coordinate i (vertexPoint (l i)) :=
        le_of_not_gt fun h => (mul_pos_of_neg_of_neg hneg (sub_neg.mpr h)).not_ge hLeft
      have hLo : coordinate i (vertexPoint (l i)) ≤ coordinate i y := by
        simpa only [lo, cast_latticeCoordinate] using (hy i).1
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr (h.trans hLo))
    · simp
    · have hRight := (hCut _).mp ((hSC (u i)).mp (hu i)) k hk
      rw [hm] at hRight
      have h : coordinate i (vertexPoint (u i)) ≤ coordinate i p :=
        sub_nonpos.mp (nonpos_of_mul_nonpos_right hRight hpos)
      have hHi : coordinate i y ≤ coordinate i (vertexPoint (u i)) := by
        simpa only [hi, cast_latticeCoordinate] using (hy i).2
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (hHi.trans h))
  let H : HexagonalRegion := ⟨lo 0, hi 0, lo 1, hi 1, lo 2, hi 2⟩
  have hBox : H.InsideTriangle n := by
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ coordJ (l 0)
      exact Int.natCast_nonneg _
    · change coordI (u 1) ≤ (n : ℤ)
      exact_mod_cast Nat.le_of_lt_succ (u 1).val.2.isLt
    · change 0 ≤ coordI (l 2) - coordJ (l 2)
      exact sub_nonneg.mpr (by exact_mod_cast
        (show (l 2).val.1.val ≤ (l 2).val.2.val from (l 2).property))
  have hHex (x : ℝ × ℝ) : x ∈ B ↔ H.realClosed x := by
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      change (lo 0 : ℝ) ≤ x.1 ∧ x.1 ≤ (hi 0 : ℝ) at h0
      change (lo 1 : ℝ) ≤ x.2 ∧ x.2 ≤ (hi 1 : ℝ) at h1
      change (lo 2 : ℝ) ≤ x.2 - x.1 ∧ x.2 - x.1 ≤ (hi 2 : ℝ) at h2
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ k
      fin_cases k
      · exact ⟨h0, h1⟩
      · exact ⟨h2, h3⟩
      · exact ⟨h4, h5⟩
  have hClosed (p : Vertex n) (hp : p ∈ S) : H.Closed (coordJ p) (coordI p) :=
    (H.realClosed_vertexPoint p).mp ((hHex (vertexPoint p)).mp (hCB ((hSC p).mp hp)))
  have hTight : H.TightBounds := by
    refine ⟨⟨coordI (l 0), hClosed _ (hl 0)⟩, ⟨coordI (u 0), hClosed _ (hu 0)⟩,
      ⟨coordJ (l 1), hClosed _ (hl 1)⟩, ⟨coordJ (u 1), hClosed _ (hu 1)⟩,
      ⟨coordJ (l 2), ?_⟩, ⟨coordJ (u 2), ?_⟩⟩
    · have h : coordJ (l 2) + H.minD = coordI (l 2) := by
        change coordJ (l 2) + (coordI (l 2) - coordJ (l 2)) = coordI (l 2)
        omega
      rw [h]
      exact hClosed _ (hl 2)
    · have h : coordJ (u 2) + H.maxD = coordI (u 2) := by
        change coordJ (u 2) + (coordI (u 2) - coordJ (u 2)) = coordI (u 2)
        omega
      rw [h]
      exact hClosed _ (hu 2)
  exact ⟨H, hBox, hTight, fun x => (⟨fun hx => hCB hx, fun hx => hBC hx⟩ : x ∈ C ↔ x ∈ B).trans (hHex x)⟩

end QtSelection.LR.Hive.Saturation
