import QtSelection.LR.Horn.Spectra.HyperplaneIntersections

/-!
# The trace chart and normalized partial-trace walls

A fixed trace determines the last spectral coordinate. Complementing a
proper nonempty subset gives the same wall in the trace slice. Choosing
the member of each complementary pair that contains a fixed coordinate
makes different normalized directions linearly independent in pairs.
-/

noncomputable section

open Filter Set
open scoped Convex Topology

namespace QtSelection.LR.Horn

abbrev HornTraceCoordinate (n : ℕ) := Fin n → ℝ

/-- Affine coordinates for lists of length (n+1) and fixed trace. -/
def hornTraceChart {n : ℕ} (t : ℝ) (p : HornTraceCoordinate n) : Fin (n + 1) → ℝ :=
  Fin.snoc p (t - ∑ i, p i)

/-- Drop the last term of a full spectral list. -/
def hornTraceProjection {n : ℕ} (g : Fin (n + 1) → ℝ) : HornTraceCoordinate n :=
  fun i ↦ g i.castSucc

theorem continuous_hornTraceChart {n : ℕ} (t : ℝ) :
    Continuous (hornTraceChart (n := n) t) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [hornTraceChart, Fin.snoc_last]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
  · simpa only [hornTraceChart, Fin.snoc_castSucc] using
      (continuous_apply j : Continuous fun p : HornTraceCoordinate n ↦ p j)

theorem continuous_hornTraceProjection {n : ℕ} :
    Continuous (hornTraceProjection (n := n)) :=
  continuous_pi fun i ↦ continuous_apply i.castSucc

theorem hornTraceChart_trace {n : ℕ} (t : ℝ) (p : HornTraceCoordinate n) :
    ∑ i, hornTraceChart t p i = t := by
  rw [Fin.sum_univ_castSucc]
  simp only [hornTraceChart, Fin.snoc_castSucc, Fin.snoc_last]
  ring

@[simp] theorem hornTraceProjection_chart {n : ℕ} (t : ℝ) (p : HornTraceCoordinate n) :
    hornTraceProjection (hornTraceChart t p) = p := by
  funext i
  simp only [hornTraceProjection, hornTraceChart, Fin.snoc_castSucc]

theorem hornTraceChart_projection {n : ℕ} {t : ℝ} {g : Fin (n + 1) → ℝ}
    (h : ∑ i, g i = t) : hornTraceChart t (hornTraceProjection g) = g := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [hornTraceChart, Fin.snoc_last, hornTraceProjection]
    rw [Fin.sum_univ_castSucc] at h
    linarith only [h]
  · exact Fin.snoc_castSucc _ _ _

theorem hornTraceChart_affine {n : ℕ} (t : ℝ) (p q : HornTraceCoordinate n) {a b : ℝ}
    (hab : a + b = 1) :
    hornTraceChart t (a • p + b • q) = a • hornTraceChart t p + b • hornTraceChart t q := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [hornTraceChart, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -t * hab
  · simp only [hornTraceChart, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply]

theorem _root_.Convex.hornTraceChart_image {n : ℕ} {C : Set (HornTraceCoordinate n)}
    (hC : Convex ℝ C) (t : ℝ) : Convex ℝ (hornTraceChart t '' C) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  exact ⟨a • p + b • q, hC hp hq ha hb hab, hornTraceChart_affine t p q hab⟩

/-- The trace-zero linear part of the chart. -/
def hornTraceLinear (n : ℕ) : HornTraceCoordinate n →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := hornTraceChart 0
  map_add' p q := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [hornTraceChart, Fin.snoc_last, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · simp only [hornTraceChart, Fin.snoc_castSucc, Pi.add_apply]
  map_smul' a p := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [hornTraceChart, Fin.snoc_last, RingHom.id_apply, Pi.smul_apply,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    · simp only [hornTraceChart, Fin.snoc_castSucc, RingHom.id_apply, Pi.smul_apply]

/-- A partial trace of a list as a linear functional. -/
def hornPartialTrace {n : ℕ} (K : Finset (Fin (n + 1))) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun s ↦ ∑ i ∈ K, s i
  map_add' p q := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a p := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The linear normal of an affine partial-trace wall in the chart. -/
def hornWallNormal {n : ℕ} (K : Finset (Fin (n + 1))) : HornTraceCoordinate n →ₗ[ℝ] ℝ :=
  (hornPartialTrace K).comp (hornTraceLinear n)

theorem hornTraceChart_eq_add_origin {n : ℕ} (t : ℝ) (p : HornTraceCoordinate n) :
    hornTraceChart t p = hornTraceChart 0 p + hornTraceChart t 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [hornTraceChart, Fin.snoc_last, Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero]
    ring
  · simp only [hornTraceChart, Fin.snoc_castSucc, Pi.add_apply, Pi.zero_apply, add_zero]

theorem hornPartialTrace_chart {n : ℕ} (K : Finset (Fin (n + 1))) (t : ℝ)
    (p : HornTraceCoordinate n) :
    (∑ i ∈ K, hornTraceChart t p i) = hornWallNormal K p + ∑ i ∈ K, hornTraceChart t 0 i := by
  conv_lhs => rw [hornTraceChart_eq_add_origin t p]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rfl

/-- Representatives of directions of proper, nonempty partial-trace walls. -/
abbrev HornWallDirection {n : ℕ} (a : Fin (n + 1)) :=
  {K : Finset (Fin (n + 1)) // a ∈ K ∧ K ≠ Finset.univ}

private theorem exists_outside {n : ℕ} (K : Finset (Fin (n + 1))) (hK : K ≠ Finset.univ) :
    ∃ j, j ∉ K := by
  have hC : Kᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hK)
  obtain ⟨j, hj⟩ := hC
  exact ⟨j, Finset.mem_compl.mp hj⟩

/-- The trace-preserving direction putting (1) in one slot and (-1) in another. -/
def hornTraceDelta {n : ℕ} (i j : Fin (n + 1)) : HornTraceCoordinate n :=
  hornTraceProjection (Pi.single i 1 - Pi.single j 1)

private theorem hornTraceLinear_delta {n : ℕ} (i j : Fin (n + 1)) :
    hornTraceLinear n (hornTraceDelta i j) = Pi.single i 1 - Pi.single j 1 := by
  change hornTraceChart 0 (hornTraceProjection (Pi.single i 1 - Pi.single j 1)) = _
  apply hornTraceChart_projection
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true, sub_self]

theorem hornWallNormal_delta {n : ℕ} (K : Finset (Fin (n + 1))) (i j : Fin (n + 1)) :
    hornWallNormal K (hornTraceDelta i j) = (if i ∈ K then 1 else 0) - (if j ∈ K then 1 else 0) := by
  change hornPartialTrace K (hornTraceLinear n (hornTraceDelta i j)) = _
  rw [hornTraceLinear_delta, map_sub]
  change (∑ k ∈ K, Pi.single i (1 : ℝ) k) - ∑ k ∈ K, Pi.single j (1 : ℝ) k = _
  simp [Pi.single_apply]

/-- Every proper normalized wall direction is nonconstant on the trace slice. -/
theorem surjective_hornWallNormal {n : ℕ} {a : Fin (n + 1)} (K : HornWallDirection a) :
    Function.Surjective (hornWallNormal K.val) := by
  obtain ⟨j, hj⟩ := exists_outside K.val K.property.2
  have h : hornWallNormal K.val (hornTraceDelta a j) = 1 := by
    rw [hornWallNormal_delta]
    simp [K.property.1, hj]
  intro t
  refine ⟨t • hornTraceDelta a j, ?_⟩
  rw [map_smul, h, smul_eq_mul, mul_one]

private theorem surjective_hornWallNormals_of_mem_diff {n : ℕ} {a : Fin (n + 1)}
    (K L : HornWallDirection a) {i : Fin (n + 1)} (hiK : i ∈ K.val) (hiL : i ∉ L.val) :
    Function.Surjective ((hornWallNormal K.val).prod (hornWallNormal L.val)) := by
  obtain ⟨j, hjK⟩ := exists_outside K.val K.property.2
  let f := (hornWallNormal K.val).prod (hornWallNormal L.val)
  let x := hornTraceDelta a i
  let y := hornTraceDelta a j
  have hx : f x = (0, 1) := by
    apply Prod.ext
    · change hornWallNormal K.val x = 0
      simp [x, hornWallNormal_delta, K.property.1, hiK]
    · change hornWallNormal L.val x = 1
      simp [x, hornWallNormal_delta, L.property.1, hiL]
  have hy : (f y).1 = 1 := by
    change hornWallNormal K.val y = 1
    simp [y, hornWallNormal_delta, K.property.1, hjK]
  let z := y - (f y).2 • x
  have hz : f z = (1, 0) := by
    change f (y - (f y).2 • x) = _
    rw [map_sub, map_smul, hx]
    apply Prod.ext
    · simpa [smul_eq_mul] using hy
    · simp [smul_eq_mul]
  intro w
  refine ⟨w.1 • z + w.2 • x, ?_⟩
  change f (w.1 • z + w.2 • x) = w
  rw [map_add, map_smul, map_smul, hz, hx]
  ext <;> simp [smul_eq_mul]

/-- Two distinct normalized output subsets give independent linear forms on
the trace chart. The anchor and the two witness slots have distinct membership
patterns and yield two independent trace-zero directions. -/
theorem surjective_hornWallNormal_prod {n : ℕ} {a : Fin (n + 1)}
    {K L : HornWallDirection a} (h : K ≠ L) :
    Function.Surjective ((hornWallNormal K.val).prod (hornWallNormal L.val)) := by
  by_cases hKL : K.val ⊆ L.val
  · have hLK : ¬ L.val ⊆ K.val := fun z ↦ h (Subtype.ext (Finset.Subset.antisymm hKL z))
    obtain ⟨i, hiL, hiK⟩ := Finset.not_subset.mp hLK
    intro w
    obtain ⟨p, hp⟩ := surjective_hornWallNormals_of_mem_diff L K hiL hiK (w.2, w.1)
    exact ⟨p, Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)⟩
  · obtain ⟨i, hiK, hiL⟩ := Finset.not_subset.mp hKL
    exact surjective_hornWallNormals_of_mem_diff K L hiK hiL

/-- A convex combination with a positive weight on a strict inequality is strict. -/
theorem weighted_add_lt {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hxy : x ≤ y) (huv : u < v) : a * x + b * u < a * y + b * v :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy ha) (mul_lt_mul_of_pos_left huv hb)

theorem affine_lt {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hxy : x < y) (huv : u < v) : a * x + b * u < a * y + b * v := by
  by_cases h : 0 < b
  · exact weighted_add_lt ha h hxy.le huv
  · have ha' : 0 < a := by linarith only [hab, h]
    simpa only [add_comm] using weighted_add_lt hb ha' huv.le hxy

theorem sum_weighted_add {n : ℕ} (K : Finset (Fin n)) (a b : ℝ) (x y : Fin n → ℝ) :
    (∑ i ∈ K, (a • x + b • y) i) = a * (∑ i ∈ K, x i) + b * (∑ i ∈ K, y i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem strictAnti_weighted_add {n : ℕ} {x y : Fin n → ℝ} {a b : ℝ}
    (hx : Antitone x) (hy : StrictAnti y) (ha : 0 ≤ a) (hb : 0 < b) :
    StrictAnti (a • x + b • y) :=
  fun _ _ hij ↦ weighted_add_lt ha hb (hx hij.le) (hy hij)

theorem pos_weighted_add {n : ℕ} {x y : Fin n → ℝ} {a b : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) (ha : 0 ≤ a) (hb : 0 < b) :
    ∀ i, 0 < (a • x + b • y) i :=
  fun i ↦ add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i)) (mul_pos hb (hy i))

end QtSelection.LR.Horn
