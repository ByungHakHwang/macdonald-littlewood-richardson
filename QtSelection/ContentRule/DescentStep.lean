import QtSelection.ContentRule.DescentOrder
import QtSelection.LR.Hive.Measure.Dual.CornerEquality

/-!
# The number of pieces of a tableau

Let the Littlewood–Richardson coefficient of the boundary of a tableau be one. The dimension of
the face of the boundary in the cone of the boundaries of hives is the dimension of the space
spanned by the support cone of the labels of the tableau, hence the number of roots. So it is the
number of distinct pieces, where a piece that occurs several times is counted once. In particular,
the face of every piece has dimension one, and a piece has no smaller pieces.

If both the tableau of a triple and the tableau of the transposed triple with exchanged inputs
have only one piece, then the two faces have dimension one. By the corner count, the three
diagrams have at most two corners in total, so one of the inputs is empty and the output is a
rectangle. Then the labels of the tableau are divisible by the number of its columns, and since
the only nonzero coordinate is one, there is only one column. The same holds for the transposed
output, so the output has only one cell.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Module QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure

variable {n : ℕ}

section Cone

variable {f g g' : Vertex n → ℝ}

/-- The support cone is the minimal face of the cone of hives that contains `f`. -/
private theorem supportCone_eq_activeFace (hf : f ∈ Cone.positiveHiveLabels n) :
    supportCone f = Cone.activeFace (Cone.hiveConstraint n) f := by
  ext g
  refine ⟨fun hg ↦ (mem_activeFace_iff_support_subset hf hg.1).mpr fun i ↦ mt fun hi ↦ ?_,
    fun hg ↦ ⟨hg.1, fun p e h ↦ ?_⟩⟩
  · rw [← Strands.weight_eq_density (Strands.index_firstHalfEdge i)] at hi ⊢
    exact hg.2 _ _ hi
  · cases hi : vertexHalfEdgeIndex p e with
    | none => rw [weight, LatticeDensities.vertexHalfEdgeWeight, hi, Option.elim_none]
    | some i =>
      rw [Strands.weight_eq_density hi] at h ⊢
      exact not_not.mp fun h' ↦ (mem_activeFace_iff_support_subset hf hg.1).mp hg h' h

private theorem add_mem_supportCone (hf : f ∈ Cone.positiveHiveLabels n)
    (hg : g ∈ supportCone f) (hg' : g' ∈ supportCone f) : g + g' ∈ supportCone f := by
  rw [supportCone_eq_activeFace hf] at *
  exact ⟨fun i ↦ by rw [map_add]; exact add_nonneg (hg.1 i) (hg'.1 i),
    Submodule.add_mem _ hg.2 hg'.2⟩

private theorem smul_mem_supportCone (hf : f ∈ Cone.positiveHiveLabels n) {c : ℝ} (hc : 0 ≤ c)
    (hg : g ∈ supportCone f) : c • g ∈ supportCone f := by
  rw [supportCone_eq_activeFace hf] at *
  exact ⟨fun i ↦ by rw [map_smul]; exact mul_nonneg hc (hg.1 i), Submodule.smul_mem _ c hg.2⟩

private theorem zero_mem_supportCone (hf : f ∈ Cone.positiveHiveLabels n) :
    0 ∈ supportCone f := by
  simpa using smul_mem_supportCone hf le_rfl (Strands.self_mem_supportCone hf)

namespace RootCoordinates

variable (R : RootCoordinates f)

private theorem value_zero (hf : f ∈ Cone.positiveHiveLabels n) (r : R.Root) :
    R.value r 0 = 0 := by
  simpa using R.value_smul 0 le_rfl f (Strands.self_mem_supportCone hf) r

private theorem value_sum (hf : f ∈ Cone.positiveHiveLabels n) {ι : Type*} (s : Finset ι)
    {g : ι → Vertex n → ℝ} (hg : ∀ i ∈ s, g i ∈ supportCone f) :
    ∑ i ∈ s, g i ∈ supportCone f ∧ ∀ r, R.value r (∑ i ∈ s, g i) = ∑ i ∈ s, R.value r (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using zero_mem_supportCone hf, by simp [R.value_zero hf]⟩
  | insert i s hi ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj ↦ hg j (mem_insert_of_mem hj)
    have h₀ := hg i (mem_insert_self i s)
    simp only [sum_insert hi]
    exact ⟨add_mem_supportCone hf h₀ h₁, fun r ↦ by rw [R.value_add _ h₀ _ h₁, h₂]⟩

/-- The number of roots is the dimension of the space spanned by the support cone. -/
private theorem finrank_span_supportCone (hf : f ∈ Cone.positiveHiveLabels n) :
    finrank ℝ (Submodule.span ℝ (supportCone f)) = Fintype.card R.Root := by
  classical
  choose g hg hgr using fun r ↦ R.realize (Pi.single r 1) fun r' ↦ by
    rw [Pi.single_apply]
    positivity
  have key (c : R.Root → ℝ) (hc : ∀ r, 0 ≤ c r) : ∑ r, c r • g r ∈ supportCone f ∧
      ∀ r, R.value r (∑ r, c r • g r) = c r := by
    obtain ⟨h₁, h₂⟩ := R.value_sum hf univ fun r _ ↦ smul_mem_supportCone hf (hc r) (hg r)
    refine ⟨h₁, fun r ↦ ?_⟩
    rw [h₂]
    simp [R.value_smul _ (hc _) _ (hg _), hgr, Pi.single_apply]
  have hspan : Submodule.span ℝ (supportCone f) = Submodule.span ℝ (Set.range g) := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
      (Submodule.span_mono (Set.range_subset_iff.mpr hg))
    obtain ⟨h₁, h₂⟩ := key (R.value · x) (R.value_nonneg x hx)
    rw [R.injective x hx _ h₁ fun r ↦ (h₂ r).symm]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rw [hspan, finrank_span_eq_card]
  refine Fintype.linearIndependent_iff.mpr fun c hc r ↦ ?_
  have h : ∑ r, (c r)⁺ • g r = ∑ r, (c r)⁻ • g r := by
    rw [← sub_eq_zero, ← sum_sub_distrib, ← hc]
    exact sum_congr rfl fun r _ ↦ by rw [← sub_smul, posPart_sub_negPart]
  have h' := congrArg (R.value r) h
  rw [(key _ fun r ↦ posPart_nonneg (c r)).2, (key _ fun r ↦ negPart_nonneg (c r)).2] at h'
  rw [← posPart_sub_negPart (c r), h', sub_self]

/-- A nonzero integral labelling has a value that is at least one. -/
private theorem exists_one_le_value (hf : f ∈ Cone.positiveHiveLabels n) {g : Vertex n → ℤ}
    (hg : (fun p ↦ (g p : ℝ)) ∈ supportCone f) (h : (fun p ↦ (g p : ℝ)) ≠ 0) :
    ∃ r, 1 ≤ R.value r fun p ↦ (g p : ℝ) := by
  by_contra! h'
  refine h (R.injective _ hg _ (zero_mem_supportCone hf) fun r ↦ ?_)
  obtain ⟨k, hk⟩ := R.integral g hg r
  have h₀ := R.value_nonneg _ hg r
  have h₁ := h' r
  rw [hk] at h₀ h₁
  have : k = 0 := le_antisymm (Int.lt_add_one_iff.mp (by exact_mod_cast h₁)) (by exact_mod_cast h₀)
  rw [hk, this, R.value_zero hf, Int.cast_zero]

end RootCoordinates

end Cone

/-- The dimension of the space of boundary directions is the dimension of the space spanned by
the support cone. -/
private theorem finrank_cappedBoundaryDirections_eq_supportCone {T : DiagramTriple}
    (hOne : coefficient T.left T.right T.output = 1) {h : Hive (T.output.colLen 0) ℝ}
    (hPos : h.val ∈ Cone.positiveHiveLabels _)
    (hBoundary : boundary h = realBoundary (shapeBoundary _ T.left T.right T.output)) :
    finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule T.left T.right T.output) =
      finrank ℝ (Submodule.span ℝ (supportCone h.val)) := by
  have hc : 0 < coefficient T.left T.right T.output := hOne.symm ▸ Nat.one_pos
  obtain ⟨hL, hR⟩ := input_height_le_output_of_coefficient_pos hc
  have hu : Subsingleton (Fibre (boundary h)) := by
    obtain ⟨h', hb, -, hu⟩ := exists_positiveHive_of_coefficient_eq_one hL hR le_rfl hOne
    rwa [hBoundary, ← hb]
  have hn := Cone.output_height_le_sum_input_heights_of_coefficient_pos hc
  refine (Cone.finrank_span_twoSidedDirections_shapeBoundary_padding hn hL hR le_rfl).trans ?_
  rw [← hBoundary, Cone.twoSidedDirections_positiveBoundary_of_unique hPos hu, ← Submodule.map_coe,
    Submodule.span_eq, Cone.finrank_boundaryDirections_of_unique hPos hu,
    supportCone_eq_activeFace hPos, Cone.span_activeFace_eq_activeKernel _ hPos]

section Pieces

variable {t U : Filling}

private theorem ne_nil_of_mem_pieces (ht : t.IsTableau) (hU : U ∈ t.pieces) : U ≠ [] := by
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hU
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C fun h ↦ t.nil_notMem_components (h ▸ hC)
  have hct : c ∈ t.cells := t.flatten_components_perm.mem_iff.mp (List.mem_flatten_of_mem hC hc)
  have h : t.entry c ∈ (t.restrict (· ∈ C)).row c.1 := by
    rw [ht.row_restrict (Filling.isUnion_of_mem_components hC)]
    exact List.mem_map.mpr ⟨c.2, List.mem_filter.mpr
      ⟨List.mem_range.mpr (Filling.mem_cells.mp hct), decide_eq_true hc⟩, rfl⟩
  intro h'
  simp [h', Filling.row] at h

private theorem length_le_of_mem_pieces (hU : U ∈ t.pieces) : U.length ≤ t.length := by
  obtain ⟨C, -, rfl⟩ := List.mem_map.mp hU
  exact (List.length_filter_le _ _).trans (by simp)

private theorem realLabels_ne_zero (ht : t.IsTableau) (hn : t.length ≤ n) (h : t ≠ []) :
    realLabels n t ≠ 0 := by
  have h₀ : realLabels n [] = 0 := by ext; simp [realLabels, tableauLabels, Filling.row]
  exact fun h' ↦ h (realLabels_injective (t' := []) ht ⟨by simp, by simp, by simp [Filling.row],
    by simp [Filling.row], by simp [Filling.row]⟩ hn (Nat.zero_le _) (h'.trans h₀.symm))

/-- The labels of a piece lie in the support cone of the labels of the tableau. -/
private theorem mem_supportCone_of_mem_pieces (ht : t.IsTableau) (hn : t.length ≤ n)
    (hU : U ∈ t.pieces) : realLabels n U ∈ supportCone (realLabels n t) := by
  have hPos {V : Filling} (hV : V ∈ t.pieces) : realLabels n V ∈ Cone.positiveHiveLabels n :=
    realLabels_mem (ht.of_mem_pieces hV) ((length_le_of_mem_pieces hV).trans hn)
  refine ⟨hPos hU, fun p e h ↦ le_antisymm ?_ (Strands.weight_nonneg (hPos hU) p e)⟩
  let w : (Vertex n → ℝ) →+ ℝ :=
    AddMonoidHom.mk' (weight · p e) fun g g' ↦ Strands.weight_add g g' p e
  change w (realLabels n t) = 0 at h
  rw [← sum_realLabels_pieces ht hn, map_list_sum, List.map_map] at h
  exact h ▸ List.single_le_sum (by
    simp only [List.mem_map]
    rintro _ ⟨V, hV, rfl⟩
    exact Strands.weight_nonneg (hPos hV) p e) _ (List.mem_map_of_mem hU)

/-- The values are additive over the pieces. -/
private theorem value_eq_sum_pieces (R : RootCoordinates (realLabels n t)) (ht : t.IsTableau)
    (hn : t.length ≤ n) (hU : U.IsTableau) (hUn : U.length ≤ n)
    (hUt : realLabels n U ∈ supportCone (realLabels n t)) (r : R.Root) :
    R.value r (realLabels n U) = (U.pieces.map fun V ↦ R.value r (realLabels n V)).sum := by
  have key (L : List Filling) (hL : ∀ V ∈ L, realLabels n V ∈ supportCone (realLabels n t)) :
      (L.map (realLabels n)).sum ∈ supportCone (realLabels n t) ∧
        R.value r (L.map (realLabels n)).sum = (L.map fun V ↦ R.value r (realLabels n V)).sum := by
    induction L with
    | nil =>
      have hPos := realLabels_mem ht hn
      exact ⟨zero_mem_supportCone hPos, R.value_zero hPos r⟩
    | cons V L ih =>
      obtain ⟨h₁, h₂⟩ := ih fun V hV ↦ hL V (List.mem_cons_of_mem _ hV)
      have hV := hL V List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      exact ⟨add_mem_supportCone (realLabels_mem ht hn) hV h₁, by rw [R.value_add _ hV _ h₁, h₂]⟩
  rw [← (key U.pieces fun V hV ↦ ?_).2, sum_realLabels_pieces hU hUn]
  have hV := mem_supportCone_of_mem_pieces hU hUn hV
  exact ⟨hV.1, fun p e h ↦ hV.2 p e (hUt.2 p e h)⟩

/-- The dimension of the face is the number of distinct pieces. -/
theorem finrank_cappedBoundaryDirections_eq_card_pieces (ht : t.IsTableau)
    (hOne : coefficient t.boundary.left t.boundary.right t.boundary.output = 1) :
    finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule t.boundary.left t.boundary.right
      t.boundary.output) = #t.pieces.toFinset := by
  have hn : t.length ≤ t.boundary.output.colLen 0 := by
    by_contra! h
    have h' : (t.row (t.boundary.output.colLen 0)).length = 0 := by
      rw [← ht.rowLen_output, YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl]
    rw [Filling.row, List.getD_eq_getElem _ _ h] at h'
    exact ht.row_ne _ (List.getElem_mem h) (List.length_eq_zero_iff.mp h')
  obtain ⟨R, e, -⟩ := exists_rootCoordinates_pieces ht hOne hn
  obtain ⟨h, hh, hBoundary⟩ := exists_hive_realLabels ht hn
  have hPos := realLabels_mem ht hn
  rw [finrank_cappedBoundaryDirections_eq_supportCone hOne (hh ▸ hPos) hBoundary, hh,
    R.finrank_span_supportCone hPos, ← Fintype.card_congr e]
  exact Fintype.card_of_subtype _ fun U ↦ List.mem_toFinset

/-- A piece can occur several times. -/
example : Filling.pieces [[0, 0]] = [[[0]], [[0]]] := by decide

/-- If the pieces are distinct, then the dimension of the face is the number of pieces. -/
theorem finrank_cappedBoundaryDirections_eq_length_pieces (ht : t.IsTableau)
    (hOne : coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hNodup : t.pieces.Nodup) :
    finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule t.boundary.left t.boundary.right
      t.boundary.output) = t.pieces.length := by
  rw [finrank_cappedBoundaryDirections_eq_card_pieces ht hOne, List.toFinset_card_of_nodup hNodup]

/-- A piece has only one piece, which is the piece itself. -/
theorem pieces_eq_singleton_of_mem_pieces (ht : t.IsTableau)
    (hOne : coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hU : U ∈ t.pieces) : U.pieces = [U] := by
  obtain ⟨R, e, he, -⟩ := exists_rootCoordinates_pieces ht hOne le_rfl
  have hUt := ht.of_mem_pieces hU
  have hUn := length_le_of_mem_pieces hU
  have hPos := realLabels_mem ht le_rfl
  have hCone := mem_supportCone_of_mem_pieces ht le_rfl hU
  have hV {V : Filling} (hV : V ∈ U.pieces) : 1 ≤ R.value (e ⟨U, hU⟩) (realLabels t.length V) := by
    have h := mem_supportCone_of_mem_pieces hUt hUn hV
    obtain ⟨r, hr⟩ := R.exists_one_le_value hPos ⟨h.1, fun p e he ↦ h.2 p e (hCone.2 p e he)⟩
      (realLabels_ne_zero (hUt.of_mem_pieces hV) ((length_le_of_mem_pieces hV).trans hUn)
        (ne_nil_of_mem_pieces hUt hV))
    by_cases hr' : e ⟨U, hU⟩ = r
    · rwa [hr']
    · have h₀ := R.support _ hCone _ h r ((he ⟨U, hU⟩ r).trans (ite_eq_right hr'))
      exact absurd (hr.trans_eq h₀) (by norm_num)
  have hLen : (U.pieces.length : ℝ) ≤ 1 := by
    have h := (he ⟨U, hU⟩ _).trans (ite_eq_left rfl)
    rw [value_eq_sum_pieces R ht le_rfl hUt hUn hCone] at h
    rw [← h]
    refine (List.length_nsmul_le_sum _ 1 ?_).trans' (by simp)
    simp only [List.mem_map]
    rintro _ ⟨V, hVU, rfl⟩
    exact hV hVU
  have hLabels := sum_realLabels_pieces hUt hUn
  have hNe : U.pieces ≠ [] := fun h ↦ by
    rw [h] at hLabels
    exact realLabels_ne_zero hUt hUn (ne_nil_of_mem_pieces ht hU) hLabels.symm
  obtain ⟨V, hL⟩ := List.length_eq_one_iff.mp
    (le_antisymm (by exact_mod_cast hLen) (List.length_pos_iff.mpr hNe))
  have hVU : V ∈ U.pieces := by simp [hL]
  rw [hL, List.map_singleton, List.sum_singleton] at hLabels
  rw [hL, realLabels_injective (hUt.of_mem_pieces hVU) hUt
    ((length_le_of_mem_pieces hVU).trans hUn) hUn hLabels]

/-- The dimension of the face of a piece is one. -/
theorem finrank_cappedBoundaryDirections_eq_one_of_mem_pieces (ht : t.IsTableau)
    (hOne : coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hU : U ∈ t.pieces) :
    finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule U.boundary.left U.boundary.right
      U.boundary.output) = 1 := by
  rw [finrank_cappedBoundaryDirections_eq_card_pieces (ht.of_mem_pieces hU)
    (ht.coefficient_eq_one_of_mem_pieces hOne hU), pieces_eq_singleton_of_mem_pieces ht hOne hU]
  rfl

end Pieces

section Transpose

variable {t : Filling}

/-- If a tableau has at most one piece, the entries of each row are equal and all nonempty rows
have the same length, then this length is at most one. -/
private theorem length_row_zero_le_one (ht : t.IsTableau)
    (hOne : coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hPiece : t.pieces.length ≤ 1) (hConst : ∀ i, ∃ k, ∀ x ∈ t.row i, x = k)
    (hLen : ∀ i, (t.row i).length = 0 ∨ (t.row i).length = (t.row 0).length) :
    (t.row 0).length ≤ 1 := by
  set b := (t.row 0).length with hb
  rcases Nat.eq_zero_or_pos b with h₀ | h₀
  · omega
  have hPos := realLabels_mem ht le_rfl
  have hLabels := sum_realLabels_pieces ht le_rfl
  have hNe : t.pieces ≠ [] := fun h ↦ by
    rw [h] at hLabels
    refine realLabels_ne_zero ht le_rfl (fun h ↦ ?_) hLabels.symm
    simp [hb, h, Filling.row] at h₀
  obtain ⟨U, hU⟩ := List.length_eq_one_iff.mp (le_antisymm hPiece (List.length_pos_iff.mpr hNe))
  obtain ⟨R, e, he, -⟩ := exists_rootCoordinates_pieces ht hOne le_rfl
  have hr := (he ⟨U, by simp [hU]⟩ _).trans (ite_eq_left rfl)
  set r := e ⟨U, by simp [hU]⟩
  rw [hU, List.map_singleton, List.sum_singleton] at hLabels
  rw [hLabels] at hr
  have h (i j : ℕ) : ∃ m : ℤ, ((t.row i).countP (· ≤ j) : ℤ) = b * m := by
    obtain ⟨k, hk⟩ := hConst i
    by_cases hj : k ≤ j
    · rw [List.countP_eq_length.mpr fun x hx ↦ decide_eq_true ((hk x hx).trans_le hj)]
      rcases hLen i with h | h
      exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
    · rw [List.countP_eq_zero.mpr fun x hx ↦ by simpa [hk x hx] using hj]
      exact ⟨0, by simp⟩
  choose m hm using h
  let g : Vertex t.length → ℤ := fun p ↦ ∑ i ∈ range p.val.2, m i p.val.1
  have hg : realLabels t.length t = (b : ℝ) • fun p ↦ (g p : ℝ) := by
    funext p
    simp only [realLabels, tableauLabels, hm, ← mul_sum, Pi.smul_apply, smul_eq_mul, g]
    push_cast
    rfl
  have hb' : (0 : ℝ) < b := by exact_mod_cast h₀
  have hgCone : (fun p ↦ (g p : ℝ)) ∈ supportCone (realLabels t.length t) := by
    have := smul_mem_supportCone hPos (inv_nonneg.mpr hb'.le) (Strands.self_mem_supportCone hPos)
    nth_rewrite 2 [hg] at this
    rwa [smul_smul, inv_mul_cancel₀ hb'.ne', one_smul] at this
  obtain ⟨k, hk⟩ := R.integral g hgCone r
  nth_rewrite 2 [hg] at hr
  rw [R.value_smul _ hb'.le _ hgCone, hk] at hr
  have hr : (b : ℤ) * k = 1 := by exact_mod_cast hr
  exact Nat.le_of_dvd one_pos (Int.ofNat_dvd.mp ⟨k, by simpa using hr.symm⟩)

private theorem le_of_mem_row (ht : t.IsTableau) {i k : ℕ} (hk : k ∈ t.row i) : k ≤ i + 1 := by
  have key (x : ℕ) : ∀ k, x < k → ∑ r ∈ range x, (t.row r).count k = 0 := by
    induction x with
    | zero => simp
    | succ x ih =>
      intro k h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
      exact Nat.le_zero.mp ((ht.lattice x k).trans (ih _ (by omega)).le)
  by_contra! h
  exact List.count_eq_zero.mp (sum_eq_zero_iff.mp (key (i + 1) k h) i (self_mem_range_succ i)) hk

private theorem rowLen_mem_rowLens {D : YoungDiagram} {i : ℕ} (h : D.rowLen i ≠ 0) :
    D.rowLen i ∈ D.rowLens.toFinset :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr
    (not_le.mp (mt YoungDiagram.rowLen_eq_zero_of_colLen_le h)), rfl⟩)

private theorem rowLen_eq_zero_of_cornerCount {D : YoungDiagram} (h : cornerCount D = 0) (i : ℕ) :
    D.rowLen i = 0 := by
  by_contra hi
  exact (card_pos.mpr ⟨_, rowLen_mem_rowLens hi⟩).ne' h

/-- If a tableau has at most one piece and the three diagrams have at most two corners in total,
then the tableau has at most one column. -/
private theorem rowLen_zero_le_one (ht : t.IsTableau)
    (hOne : coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hPiece : t.pieces.length ≤ 1) (hCorner : cornerCount t.boundary.left +
      cornerCount t.boundary.right + cornerCount t.boundary.output ≤ 2) :
    t.boundary.output.rowLen 0 ≤ 1 := by
  by_contra! h₀
  have hOut := card_pos.mpr ⟨_, rowLen_mem_rowLens (D := t.boundary.output) (i := 0) (by omega)⟩
  change 0 < cornerCount _ at hOut
  have hLeft (h : cornerCount t.boundary.left = 0) (i : ℕ) : 0 ∉ t.row i := by
    rw [← List.count_eq_zero, ← ht.rowLen_left]
    exact rowLen_eq_zero_of_cornerCount h i
  have hRight (h : cornerCount t.boundary.right = 0) {i x : ℕ} (hx : x ∈ t.row i) : x = 0 := by
    by_contra hx₀
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx₀
    have h := rowLen_eq_zero_of_cornerCount h k
    rw [ht.rowLen_right, List.count_eq_zero] at h
    have hi : i < t.length := by
      by_contra! hi
      simp [Filling.row, List.getElem?_eq_none hi] at hx
    rw [Filling.row, List.getD_eq_getElem _ _ hi] at hx
    exact h (List.mem_flatten_of_mem (List.getElem_mem hi) hx)
  rw [ht.rowLen_output] at h₀
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (zero_lt_one.trans h₀)
  have hOut' : cornerCount t.boundary.output ≤ 1 := by
    by_contra! h
    exact hLeft (by omega) 0 (hRight (by omega) hx ▸ hx)
  refine h₀.not_ge (length_row_zero_le_one ht hOne hPiece (fun i ↦ ?_) fun i ↦ ?_)
  · by_cases h : cornerCount t.boundary.right = 0
    · exact ⟨0, fun x hx ↦ hRight h hx⟩
    have hLeft := hLeft (by omega)
    refine ⟨i + 1, fun x hx ↦ le_antisymm (le_of_mem_row ht hx) ?_⟩
    clear * - hLeft ht hx
    induction i generalizing x with
    | zero => exact Nat.one_le_iff_ne_zero.mpr fun h ↦ hLeft 0 (h ▸ hx)
    | succ i ih =>
      by_contra! h
      refine List.countP_eq_zero.mp (Nat.le_zero.mp ((ht.column i i).trans (le_of_eq ?_))) x hx
        (decide_eq_true (by omega))
      exact List.countP_eq_zero.mpr fun y hy ↦ by simpa using ih y hy
  · rw [← ht.rowLen_output, ← ht.rowLen_output]
    by_contra! h
    exact h.2 (card_le_one.mp hOut' _ (rowLen_mem_rowLens h.1) _
      (rowLen_mem_rowLens (by rw [ht.rowLen_output]; omega)))

/-- If the tableau of an LR-one triple with more than one output cell has only one piece, then the
tableau of the transposed triple with exchanged inputs has at least two pieces. -/
theorem two_le_length_pieces_transpose {t' : Filling} (ht : t.IsTableau) (ht' : t'.IsTableau)
    (hOne : coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hBoundary : t'.boundary = swapInputs t.boundary.transpose)
    (hCard : 1 < t.boundary.output.card) (hPiece : t.pieces.length = 1) :
    2 ≤ t'.pieces.length := by
  by_contra! h
  have hOne' : coefficient t'.boundary.left t'.boundary.right t'.boundary.output = 1 := by
    rw [hBoundary]
    exact (Inflation.coefficient_transpose_inputSwap _ _ _).trans hOne
  have hFace := finrank_cappedBoundaryDirections_eq_card_pieces ht hOne
  have hFace' := finrank_cappedBoundaryDirections_eq_card_pieces ht' hOne'
  have hc := t.pieces.toFinset_card_le
  have hc' := t'.pieces.toFinset_card_le
  have hSum := Inflation.finrank_cappedBoundaryDirections_add_reflected_eq_cornerCounts hOne
  have hSum' := Inflation.finrank_cappedBoundaryDirections_add_reflected_eq_cornerCounts hOne'
  have h₁ := rowLen_zero_le_one ht hOne hPiece.le (by
    rw [← hSum, hFace]
    rw [hBoundary] at hFace'
    change finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule t.boundary.right.transpose
      t.boundary.left.transpose t.boundary.output.transpose) = _ at hFace'
    omega)
  have h₂ := rowLen_zero_le_one ht' hOne' (by omega) (by
    rw [← hSum', hFace', hBoundary]
    change _ + finrank ℝ (Inflation.cappedBoundaryDirectionSubmodule
      t.boundary.left.transpose.transpose t.boundary.right.transpose.transpose
      t.boundary.output.transpose.transpose) ≤ 2
    rw [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose,
      YoungDiagram.transpose_transpose, hFace]
    omega)
  rw [hBoundary] at h₂
  change t.boundary.output.transpose.rowLen 0 ≤ 1 at h₂
  rw [YoungDiagram.rowLen_transpose] at h₂
  refine hCard.not_ge (card_le_one.mpr ?_)
  have key {c : ℕ × ℕ} (hc : c ∈ t.boundary.output.cells) : c = (0, 0) := by
    have hc₁ := YoungDiagram.mem_iff_lt_rowLen.mp (t.boundary.output.up_left_mem
      (Nat.zero_le c.1) le_rfl ((YoungDiagram.mem_cells _).mp hc))
    have hc₂ := YoungDiagram.mem_iff_lt_colLen.mp (t.boundary.output.up_left_mem
      le_rfl (Nat.zero_le c.2) ((YoungDiagram.mem_cells _).mp hc))
    exact Prod.ext (by omega) (by omega)
  exact fun c hc c' hc' ↦ (key hc).trans (key hc').symm

end Transpose

end QtSelection.ContentRule
