import QtSelection.ContentRule.ContentPair
import QtSelection.ContentRule.HookProduct
import QtSelection.ContentRule.RowProjections

/-!
# The content rule on the union graph

The theorem on the content rule is proved for the tangent space of the union graph,
for integer matrices of the right projections onto the spaces of readings. The
existence of these projections is a hypothesis.
-/

noncomputable section

namespace QtSelection.ContentRule

open Matrix Geometry Geometry.Replication QtSelection.Macdonald

/-- The integer matrices `P a l` are the right projections onto the spaces of readings
of the triple at all hooks. -/
def IsProjectionFamily (T : DiagramTriple) (P : ℕ → ℕ → Cell → Cell → ℤ) : Prop :=
  ∀ a l, IsRightProjection (rowForm (cellPosition T (a := a) (l := l)) ℂ)
    (readingSpace ℂ T (graphTangentSpace T) a l)
    (Matrix.toLin' ((hookMatrix T (P a l) a l).map (Int.cast : ℤ → ℂ)))

section Cast

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
private theorem cast_mul_mulVec (M N : Matrix ι ι ℤ) (v : ι → ℂ) :
    (M * N).map (Int.cast : ℤ → ℂ) *ᵥ v = M.map Int.cast *ᵥ (N.map Int.cast *ᵥ v) := by
  rw [Matrix.mulVec_mulVec]
  exact congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ))

private theorem cast_one_sub_mulVec (M : Matrix ι ι ℤ) (v : ι → ℂ) :
    (1 - M).map (Int.cast : ℤ → ℂ) *ᵥ v = v - M.map Int.cast *ᵥ v := by
  rw [Matrix.map_sub _ Int.cast_sub, Matrix.map_one _ Int.cast_zero Int.cast_one,
    Matrix.sub_mulVec, Matrix.one_mulVec]

omit [DecidableEq ι] in
private theorem submatrix_cast_mulVec (e : ι ≃ κ) (M : Matrix κ κ ℤ) (v : ι → ℂ) (s : ι) :
    ((M.submatrix e e).map (Int.cast : ℤ → ℂ) *ᵥ v) s =
      (M.map Int.cast *ᵥ (v ∘ e.symm)) (e s) :=
  Fintype.sum_equiv e _ _ fun t ↦ by simp

end Cast

variable {T : DiagramTriple}

/-- The trace of the right projection is the dimension of the graded piece. -/
theorem IsProjectionFamily.trace {P : ℕ → ℕ → Cell → Cell → ℤ} (hP : IsProjectionFamily T P)
    (a l : ℕ) : Matrix.trace (hookMatrix T (P a l) a l) =
      eulerHookTable ℂ T.diagram (graphTangentSpace T) (a, l) +
        hookMultiplicity T.left a l + hookMultiplicity T.right a l := by
  have h := (hP a l).trace
  rw [Matrix.trace_toLin'_eq, finrank_readingSpace] at h
  have h' : Matrix.trace (hookMatrix T (P a l) a l) =
      (lowerHookSectorRank ℂ T.diagram (graphTangentSpace T) a l : ℤ) := by
    have : ((Matrix.trace (hookMatrix T (P a l) a l) : ℤ) : ℂ) =
        (lowerHookSectorRank ℂ T.diagram (graphTangentSpace T) a l : ℂ) := by
      rw [← h]
      simp [Matrix.trace]
    exact_mod_cast this
  rw [eulerHookTable_apply, eulerHookExponent, h']
  simp only [DiagramTriple.diagram_left, DiagramTriple.diagram_right]
  ring

/-- The right projections of an LR-one triple and of its transpose satisfy `P' J = J (1 - P)`. -/
theorem IsProjectionFamily.transposeRelation (hOne : LR.coefficient T.left T.right T.output = 1)
    {P P' : ℕ → ℕ → Cell → Cell → ℤ} (hP : IsProjectionFamily T P)
    (hP' : IsProjectionFamily T.transpose P') (a l : ℕ) :
    TransposeRelation T (P a l) (P' l a) a l := by
  set J := readingShift T a l ℂ
  have hX' : (readingSpace ℂ T.transpose (graphTangentSpace T.transpose) l a).comap J.toLinearMap =
      (rowForm (cellPosition T (a := a) (l := l)) ℂ).orthogonal
        (readingSpace ℂ T (graphTangentSpace T) a l) :=
    Submodule.ext (readingShift_mem_readingSpace_iff a l hOne)
  have hX : (readingSpace ℂ T (graphTangentSpace T) a l).map J.toLinearMap =
      (rowForm (cellPosition T.transpose (a := l) (l := a)) ℂ).orthogonal
        (readingSpace ℂ T.transpose (graphTangentSpace T.transpose) l a) := by
    ext w
    rw [← readingShift_symm_mem_readingSpace_iff a l hOne w]
    exact Submodule.mem_map_equiv _
  have hB := rowForm_nondegenerate (cellPosition_injective (T := T) (a := a) (l := l)) ℂ
  have hB' := rowForm_nondegenerate
    (cellPosition_injective (T := T.transpose) (a := l) (l := a)) ℂ
  have h := (hP a l).unique hB (.of_dual hB hB' J hX' hX (hP' l a))
  have key (v : hookCells T a l → ℂ) :
      (hookMatrix T.transpose (P' l a) l a).map (Int.cast : ℤ → ℂ) *ᵥ J v =
        J (v - (hookMatrix T (P a l) a l).map (Int.cast : ℤ → ℂ) *ᵥ v) := by
    have hv := congrArg J (LinearMap.congr_fun h v)
    simp only [Matrix.toLin'_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply] at hv
    rw [map_sub, hv, sub_sub_cancel]
  refine Matrix.map_injective (Int.cast_injective (α := ℂ)) (Matrix.toLin'.injective ?_)
  refine LinearMap.ext fun v ↦ funext fun s ↦ ?_
  have hs := congrFun (key v) (transposeEquiv T a l s)
  rw [readingShift_apply, readingShift_apply, Function.comp_apply, Equiv.symm_apply_apply] at hs
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, cast_mul_mulVec, cast_mul_mulVec,
    submatrix_cast_mulVec, hs, cast_one_sub_mulVec]

/-- The theorem on the content rule for an LR-one triple whose right projections have
integer entries, for the triple and for its transpose. -/
theorem contentSelection_of_projectionFamilies
    (P : DiagramTriple → ℕ → ℕ → Cell → Cell → ℤ)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (hP : IsProjectionFamily T (P T)) (hP' : IsProjectionFamily T.transpose (P T.transpose)) :
    stableStructureCoeff T.left T.right T.output =
        T.selectedCellProduct (contentSelection T (P T)) ∧
      ∀ s ∈ T.taggedCells,
        (T.transpose = T ∧ content s = 0 → s ∉ contentSelection T (P T)) ∧
        (¬ (T.transpose = T ∧ content s = 0) → (s ∈ contentSelection T (P T) ↔
          transposeCell s ∉ contentSelection T.transpose (P T.transpose))) :=
  contentSelection_of_projections P T hOne
    (stableStructureCoeff_eq_hookProduct_graphTangentSpace hOne) hP.trace
    fun a l ↦ hP.transposeRelation hOne hP' a l

end QtSelection.ContentRule
