import QtSelection.ContentRule.ClosedWalks
import QtSelection.ContentRule.RowPairing
import QtSelection.ContentRule.StrandRoots
import QtSelection.ContentRule.TableauLabels

/-!
# The order of the pieces of a tableau

Let the Littlewood–Richardson coefficient of the boundary of a tableau be one. The labels of the
pieces lie in the support cone of the labels of the tableau. Their coordinates at the roots are
natural numbers and not all zero, and there are at least as many pieces as the sum of the
coordinates of the tableau. Therefore every piece has one coordinate one and all others zero, and
the distinct pieces correspond to the roots. A piece can occur several times.

The form `E` of two pieces is one or zero, according to whether they are equal, minus a sum over
the crossings of their strands. Since the crossings do not form a cycle, `E(U,U) = 1`, and the
pieces can be listed such that `E(U,V) = 0` if `U` comes before a different piece `V`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure
  QtSelection.LR.Hive.Fulton QtSelection.LR.Hive.Saturation Relation Strands

variable {n : ℕ} {t U : Filling}

/-! ### Pieces -/

private theorem length_le_of_mem_pieces (hU : U ∈ t.pieces) : U.length ≤ t.length := by
  obtain ⟨C, -, rfl⟩ := List.mem_map.mp hU
  exact (List.length_filter_le _ _).trans (by simp)

private theorem ne_nil_of_mem_pieces (hU : U ∈ t.pieces) : U ≠ [] := by
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hU
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil C fun h ↦ t.nil_notMem_components (h ▸ hC)
  have hct := Filling.mem_cells.mp (t.flatten_components_perm.mem_iff.mp
    (List.mem_flatten.mpr ⟨C, hC, hc⟩))
  have hlt : c.1 < t.length := by
    by_contra h
    simp [Filling.row, List.getElem?_eq_none (not_lt.mp h)] at hct
  refine List.ne_nil_of_mem (a := t.restrictRow (· ∈ C) c.1) (List.mem_filter.mpr
    ⟨List.mem_map_of_mem (List.mem_range.mpr hlt), decide_eq_true ?_⟩)
  exact List.ne_nil_of_mem (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨List.mem_range.mpr hct, decide_eq_true hc⟩))

private theorem colLen_boundary_le (t : Filling) (r : Role) :
    (t.boundary.diagram r).colLen 0 ≤ t.length := by
  refine not_lt.mp fun h ↦ ?_
  have := YoungDiagram.mem_iff_lt_colLen.mpr h
  rw [← YoungDiagram.mem_cells] at this
  cases r <;> simp [DiagramTriple.diagram, Filling.boundary, Filling.shape] at this

private theorem isTableau_nil : Filling.IsTableau [] where
  row_ne := by simp
  row_weak := by simp
  zeros _ := by simp [Filling.row]
  column _ _ := by simp [Filling.row]
  lattice _ _ := by simp [Filling.row]

/-! ### The support cone -/

section Cone

variable {f g g' : Vertex n → ℝ}

private theorem weight_zero (p : Vertex n) (e : VertexHalfEdge EdgeOrientation) :
    weight 0 p e = 0 := by
  rw [← zero_smul ℝ (0 : Vertex n → ℝ), weight_smul, zero_mul]

private theorem weight_sum (L : List (Vertex n → ℝ)) (p : Vertex n)
    (e : VertexHalfEdge EdgeOrientation) : weight L.sum p e = (L.map (weight · p e)).sum := by
  induction L with
  | nil => exact weight_zero p e
  | cons g L ih => rw [List.sum_cons, weight_add, ih, List.map_cons, List.sum_cons]

private theorem zero_mem_supportCone : 0 ∈ supportCone f :=
  ⟨(mem_positiveHiveLabels_iff_density_nonnegative rfl).mpr fun i ↦
    (congrFun (densityLinear n).map_zero i).ge, fun p e _ ↦ weight_zero p e⟩

private theorem add_mem_supportCone (hg : g ∈ supportCone f) (hg' : g' ∈ supportCone f) :
    g + g' ∈ supportCone f := by
  refine ⟨(mem_positiveHiveLabels_iff_density_nonnegative ?_).mpr fun i ↦ ?_, fun p e he ↦ ?_⟩
  · rw [Pi.add_apply, (Cone.mem_positiveHiveLabels_iff.mp hg.1).1,
      (Cone.mem_positiveHiveLabels_iff.mp hg'.1).1, add_zero]
  · exact (add_nonneg (density_nonnegative hg.1 i) (density_nonnegative hg'.1 i)).trans_eq
      (congrFun ((densityLinear n).map_add g g') i).symm
  · rw [weight_add, hg.2 p e he, hg'.2 p e he, add_zero]

/-- The summands of a labelling lie in its support cone. -/
private theorem mem_supportCone_of_mem {L : List (Vertex n → ℝ)} (hL : L.sum = f)
    (h : ∀ g ∈ L, g ∈ Cone.positiveHiveLabels n) (hg : g ∈ L) : g ∈ supportCone f := by
  refine ⟨h g hg, fun p e he ↦ le_antisymm ?_ (weight_nonneg (h g hg) p e)⟩
  rw [← he, ← hL, weight_sum]
  refine List.single_le_sum (fun x hx ↦ ?_) _ (List.mem_map_of_mem hg)
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hx
  exact weight_nonneg (h g' hg') p e

private theorem value_zero (R : RootCoordinates f) (r : R.Root) : R.value r 0 = 0 := by
  rw [← zero_smul ℝ (0 : Vertex n → ℝ), R.value_smul 0 le_rfl _ zero_mem_supportCone, zero_mul]

private theorem value_sum (R : RootCoordinates f) {L : List (Vertex n → ℝ)}
    (hL : ∀ g ∈ L, g ∈ supportCone f) (r : R.Root) :
    L.sum ∈ supportCone f ∧ R.value r L.sum = (L.map (R.value r)).sum := by
  induction L with
  | nil => exact ⟨zero_mem_supportCone, value_zero R r⟩
  | cons g L ih =>
    obtain ⟨h, h'⟩ := ih fun g hg ↦ hL g (.tail _ hg)
    have hg := hL g (.head _)
    rw [List.sum_cons, List.map_cons, List.sum_cons, R.value_add g hg _ h, h']
    exact ⟨add_mem_supportCone hg h, rfl⟩

/-- The coordinates of a nonzero integral labelling in the support cone have at least the sum one.
If the sum is one, then the labelling is a unit. -/
private theorem isUnit_of_sum_le_one (R : RootCoordinates f) {g : Vertex n → ℤ}
    (hg : (fun p ↦ (g p : ℝ)) ∈ supportCone f) (hne : (fun p ↦ (g p : ℝ)) ≠ 0) :
    1 ≤ ∑ r, R.value r (fun p ↦ (g p : ℝ)) ∧
      (∑ r, R.value r (fun p ↦ (g p : ℝ)) ≤ 1 → R.IsUnit fun p ↦ (g p : ℝ)) := by
  set g' : Vertex n → ℝ := fun p ↦ (g p : ℝ)
  have h₀ := R.value_nonneg g' hg
  obtain ⟨r, hr⟩ : ∃ r, R.value r g' ≠ 0 := by
    by_contra! h
    exact hne (R.injective g' hg 0 zero_mem_supportCone fun r ↦ (h r).trans (value_zero R r).symm)
  have h₁ : 1 ≤ R.value r g' := by
    obtain ⟨k, hk⟩ := R.integral g hg r
    have hpos := (h₀ r).lt_of_ne' hr
    rw [hk] at hpos ⊢
    exact_mod_cast hpos
  refine ⟨h₁.trans (single_le_sum (fun r _ ↦ h₀ r) (mem_univ r)), fun h ↦ ⟨hg, r, ?_, ?_⟩⟩
  · exact le_antisymm ((single_le_sum (fun r _ ↦ h₀ r) (mem_univ r)).trans h) h₁
  · intro r' hr'
    classical
    have := sum_le_univ_sum_of_nonneg (s := {r', r}) h₀
    rw [sum_pair hr'] at this
    linarith [h₀ r']

end Cone

/-! ### The coordinates of the pieces -/

private theorem le_one_of_sum_le_length {α : Type*} {F : α → ℝ} {L : List α}
    (h₁ : ∀ x ∈ L, 1 ≤ F x) (h : (L.map F).sum ≤ L.length) : ∀ x ∈ L, F x ≤ 1 := by
  have h' : (L.map fun x ↦ F x - 1).sum = (L.map F).sum - L.length := by
    clear h h₁
    induction L with
    | nil => simp
    | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
  intro x hx
  have := List.single_le_sum (l := L.map fun x ↦ F x - 1) (fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact sub_nonneg.mpr (h₁ x hx)) _ (List.mem_map_of_mem hx)
  linarith

private theorem sum_map_sum {α β : Type*} [Fintype β] (F : β → α → ℝ) (L : List α) :
    (L.map fun x ↦ ∑ r, F r x).sum = ∑ r, (L.map (F r)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

open Classical in
/-- The distinct pieces of the tableau of an LR-one triple are the units of the root coordinates,
and their crossings do not form a cycle. -/
theorem exists_rootCoordinates_pieces (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hn : t.length ≤ n) :
    ∃ (R : RootCoordinates (realLabels n t)) (e : {U // U ∈ t.pieces} ≃ R.Root),
      (∀ (U : {U // U ∈ t.pieces}) r, R.value r (realLabels n U) = if e U = r then 1 else 0) ∧
      ∀ g, ¬ TransGen (fun g g' ↦ R.IsUnit g ∧ R.IsUnit g' ∧ Crosses g g') g g := by
  have hf := realLabels_mem ht hn
  obtain ⟨R, hR⟩ : ∃ R : RootCoordinates (realLabels n t), ∀ g,
      ¬ TransGen (fun g g' ↦ R.IsUnit g ∧ R.IsUnit g' ∧ Crosses g g') g g := by
    have hN (r : Role) := (colLen_boundary_le t r).trans hn
    obtain ⟨h, hh, hb⟩ := exists_hive_realLabels ht hn
    rw [← hh] at hf ⊢
    exact exists_rootCoordinates hf (not_transGen_walkStep hN hOne hf hb)
      (exists_weight_eq_zero hN hOne hf hb)
  have hTab {U} (hU : U ∈ t.pieces) := ht.of_mem_pieces hU
  have hLen {U} (hU : U ∈ t.pieces) : U.length ≤ n := (length_le_of_mem_pieces hU).trans hn
  have hSum := sum_realLabels_pieces ht hn
  have hMem {U} (hU : U ∈ t.pieces) : realLabels n U ∈ supportCone (realLabels n t) := by
    refine mem_supportCone_of_mem hSum (fun g hg ↦ ?_) (List.mem_map_of_mem hU)
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hg
    exact realLabels_mem (hTab hV) (hLen hV)
  have hVal (r : R.Root) : R.value r (realLabels n t) =
      (t.pieces.map fun U ↦ R.value r (realLabels n U)).sum := by
    have := (value_sum R (L := t.pieces.map (realLabels n)) (fun g hg ↦ by
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hg
      exact hMem hV) r).2
    rwa [hSum, List.map_map] at this
  have hNe {U} (hU : U ∈ t.pieces) : realLabels n U ≠ 0 := fun h ↦
    ne_nil_of_mem_pieces hU (realLabels_injective (hTab hU) isTableau_nil (hLen hU)
      (Nat.zero_le n) (h.trans (funext fun p ↦ by simp [realLabels, tableauLabels, Filling.row])))
  have hOneLe {U} (hU : U ∈ t.pieces) : 1 ≤ ∑ r, R.value r (realLabels n U) ∧
      (∑ r, R.value r (realLabels n U) ≤ 1 → R.IsUnit (realLabels n U)) :=
    isUnit_of_sum_le_one R (hMem hU) (hNe hU)
  have hUnit {U} (hU : U ∈ t.pieces) : R.IsUnit (realLabels n U) := by
    refine (hOneLe hU).2 (le_one_of_sum_le_length (fun V hV ↦ (hOneLe hV).1) ?_ U hU)
    rw [sum_map_sum, ← sum_congr rfl fun r _ ↦ hVal r, R.sum_value _ (self_mem_supportCone hf)]
    exact le_length_pieces ht hn
  choose e he he' using fun U : {U // U ∈ t.pieces} ↦ (hUnit U.2).2
  have hE (U : {U // U ∈ t.pieces}) (r) :
      R.value r (realLabels n U) = if e U = r then 1 else 0 := by
    split_ifs with h
    exacts [h ▸ he U, he' U r (Ne.symm h)]
  refine ⟨R, .ofBijective e ⟨fun U V h ↦ Subtype.ext ?_, fun r ↦ ?_⟩, hE, hR⟩
  · refine realLabels_injective (hTab U.2) (hTab V.2) (hLen U.2) (hLen V.2)
      (R.injective _ (hMem U.2) _ (hMem V.2) fun r ↦ ?_)
    rw [hE, hE, h]
  · by_contra! h
    refine (R.value_pos r).ne' ((hVal r).trans (List.sum_eq_zero fun x hx ↦ ?_))
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hx
    exact (hE ⟨V, hV⟩ r).trans (ite_eq_right (h _))

/-! ### The form `E` and the order -/

private theorem rowForm_cast (v w : Role × Fin n → ℤ) :
    rowForm rowPosition ℝ (fun p ↦ (v p : ℝ)) (fun p ↦ (w p : ℝ)) = rowForm rowPosition ℤ v w := by
  simp only [rowForm, Matrix.toBilin'_apply, Matrix.of_apply]
  push_cast
  rfl

/-- There is a relation without cycles between the pieces such that the form `E` of two pieces that
are not related is one or zero, according to whether they are equal. -/
private theorem rowForm_pieces (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    (hn : t.length ≤ n) :
    ∃ r : Filling → Filling → Prop, (∀ U, ¬ TransGen r U U) ∧
      ∀ U ∈ t.pieces, ∀ V ∈ t.pieces, ¬ r U V →
        rowForm (rowPosition (N := n)) ℤ (fun p ↦ (U.boundary.diagram p.1).rowLen p.2)
          (fun p ↦ (V.boundary.diagram p.1).rowLen p.2) = if U = V then 1 else 0 := by
  classical
  obtain ⟨R, e, he, hR⟩ := exists_rootCoordinates_pieces ht hOne hn
  have hRows {U} (hU : U ∈ t.pieces) : labelRows (realLabels n U) =
      fun p ↦ (((U.boundary.diagram p.1).rowLen p.2 : ℤ) : ℝ) := funext fun p ↦ by
    rw [labelRows_realLabels (ht.of_mem_pieces hU) ((length_le_of_mem_pieces hU).trans hn),
      Int.cast_natCast]
  have hUnit {U} (hU : U ∈ t.pieces) : R.IsUnit (realLabels n U) := by
    refine ⟨mem_supportCone_of_mem (sum_realLabels_pieces ht hn) (fun g hg ↦ ?_)
      (List.mem_map_of_mem hU), e ⟨U, hU⟩, ?_, fun r hr ↦ ?_⟩
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hg
      exact realLabels_mem (ht.of_mem_pieces hV) ((length_le_of_mem_pieces hV).trans hn)
    · exact (he ⟨U, hU⟩ _).trans (ite_eq_left rfl)
    · exact (he ⟨U, hU⟩ _).trans (ite_eq_right hr.symm)
  refine ⟨fun U V ↦ R.IsUnit (realLabels n U) ∧ R.IsUnit (realLabels n V) ∧
    Crosses (realLabels n U) (realLabels n V), fun U h ↦ hR _ (h.lift _ fun _ _ h ↦ h),
    fun U hU V hV h ↦ ?_⟩
  have hcross (p) (d) : through (realLabels n U) p d * through (realLabels n V) p d.ccw = 0 := by
    have h₀ {W} (hW : W ∈ t.pieces) (d) : 0 ≤ through (realLabels n W) p d :=
      le_min (weight_nonneg (hUnit hW).1.1 p _) (weight_nonneg (hUnit hW).1.1 p _)
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    exact h ⟨hUnit hU, hUnit hV, p, d, (h₀ hU d).lt_of_ne' h₁, (h₀ hV _).lt_of_ne' h₂⟩
  have := rowForm_labelRows_eq_sub (R.sum_mul _ (hUnit hU).1 _ (hUnit hV).1)
  simp only [hcross, sum_const_zero, sub_zero, he ⟨U, hU⟩, he ⟨V, hV⟩, hRows hU, hRows hV] at this
  rw [← Int.cast_inj (α := ℝ), ← rowForm_cast, this]
  simp [e.injective.eq_iff]

/-- The form `E` is one on every piece of the tableau of an LR-one triple. -/
theorem rowForm_piece_self (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    {N : ℕ} (hN : t.length ≤ N) {U : Filling} (hU : U ∈ t.pieces) :
    rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.boundary.diagram p.1).rowLen p.2)
      (fun p ↦ (U.boundary.diagram p.1).rowLen p.2) = 1 := by
  obtain ⟨r, hr, h⟩ := rowForm_pieces ht hOne hN
  simpa using h U hU U hU fun h ↦ hr U (.single h)

/-- The pieces of the tableau of an LR-one triple can be listed such that the form `E` vanishes
if the first argument comes before the second one and is different from it. -/
theorem exists_perm_pieces (ht : t.IsTableau)
    (hOne : LR.coefficient t.boundary.left t.boundary.right t.boundary.output = 1)
    {N : ℕ} (hN : t.length ≤ N) :
    ∃ L : List Filling, L.Perm t.pieces ∧ L.Pairwise fun U V ↦ U = V ∨
      rowForm (rowPosition (N := N)) ℤ (fun p ↦ (U.boundary.diagram p.1).rowLen p.2)
        (fun p ↦ (V.boundary.diagram p.1).rowLen p.2) = 0 := by
  classical
  obtain ⟨r, hr, h⟩ := rowForm_pieces ht hOne hN
  let ρ (U : Filling) : ℕ := #{W ∈ t.pieces.toFinset | TransGen r W U}
  have hρ {U V} (hU : U ∈ t.pieces) (hUV : r U V) : ρ U < ρ V := by
    refine card_lt_card ((ssubset_iff_of_subset fun W hW ↦ ?_).mpr ⟨U, ?_, ?_⟩)
    · exact mem_filter.mpr ⟨(mem_filter.mp hW).1, (mem_filter.mp hW).2.tail hUV⟩
    · exact mem_filter.mpr ⟨List.mem_toFinset.mpr hU, .single hUV⟩
    · exact fun h ↦ hr U (mem_filter.mp h).2
  have hPerm := List.mergeSort_perm t.pieces fun U V ↦ decide (ρ V ≤ ρ U)
  refine ⟨_, hPerm, (List.pairwise_mergeSort (fun U V W h h' ↦ ?_) (fun U V ↦ ?_)
    t.pieces).imp_of_mem fun {U V} hU hV hUV ↦ ?_⟩
  · simp only [decide_eq_true_eq] at h h' ⊢
    exact h'.trans h
  · simpa using le_total (ρ V) (ρ U)
  · have hU := hPerm.mem_iff.mp hU
    have := h U hU V (hPerm.mem_iff.mp hV) fun h ↦ (hρ hU h).not_ge (of_decide_eq_true hUV)
    by_cases hEq : U = V
    exacts [.inl hEq, .inr (this.trans (ite_eq_right hEq))]

end QtSelection.ContentRule
