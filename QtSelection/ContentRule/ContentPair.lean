import QtSelection.ContentRule.GraphTangents
import QtSelection.ContentRule.RightProjections
import QtSelection.ContentRule.TracePairing
import QtSelection.Macdonald.Duality.LRConjugation

/-!
# Transposition and the right projections

For an LR-one triple, the map `J` takes the orthogonal complement of the space of
readings onto the space of readings of the transposed triple. So the right
projections of the two triples satisfy the relation used by the content rule.
-/

noncomputable section

namespace QtSelection.ContentRule

open Matrix MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication

section Shift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (e : ι ≃ κ) (r : κ → Role) (c : κ → ℤ)

private theorem shift_equiv : shift (r ∘ e) (c ∘ e) = (shift r c).submatrix e e := by
  ext s t
  simp [shift, isNext_equiv, IsFirst, e.surjective.forall]

private theorem shift_neg_mul_shift
    (hc : ∀ s t, r s = .output → r t = .output → c s = c t → s = t) :
    shift r (fun s ↦ -c s) * shift r c = 1 := by
  have hc' : ∀ s t, r s = .output → r t = .output → -c s = -c t → s = t :=
    fun s t hs ht h ↦ hc s t hs ht (neg_injective h)
  have hB : blockMap r (fun s ↦ -c s) = blockMap r c := by
    ext s t
    simp [blockMap]
  have h₁ := shift_mul_raise hc
  have h₂ := shift_mul_raise hc'
  simp only [neg_neg, hB] at h₂
  calc shift r (fun s ↦ -c s) * shift r c
      = shift r (fun s ↦ -c s) * (shift r c * raise r c) * lower r c := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, raise_mul_lower hc, Matrix.mul_one]
    _ = raise r c * (blockMap r c * blockMap r c) * lower r c := by
        rw [h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc (raise r c)]
    _ = 1 := by rw [blockMap_mul_self hc, Matrix.mul_one, raise_mul_lower hc]

end Shift

variable (T : DiagramTriple) (a l : ℕ)

private theorem content_transposeCell (s : Cell) : content (transposeCell s) = -content s := by
  simp [content, transposeCell]

private theorem hookShift_transpose :
    (hookShift T.transpose l a).submatrix (transposeEquiv T a l) (transposeEquiv T a l) =
      shift (fun s : hookCells T a l ↦ s.1.1) fun s ↦ -content s.1 := by
  rw [hookShift, ← shift_equiv]
  exact congrArg (shift _) (funext fun s ↦ content_transposeCell s.1)

private theorem hookShift_transpose_mul :
    (hookShift T.transpose l a).submatrix (transposeEquiv T a l) (transposeEquiv T a l) *
      hookShift T a l = 1 := by
  rw [hookShift_transpose, hookShift]
  exact shift_neg_mul_shift _ _ fun s t hs ht ↦ hookCells_injective s t (hs.trans ht.symm)

private theorem map_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Type*) [Field K]
    {M N : Matrix ι ι ℤ} (h : M * N = 1) :
    M.map (Int.cast : ℤ → K) * N.map (Int.cast : ℤ → K) = 1 := by
  have := congrArg (fun M ↦ M.map (Int.castRingHom K)) h
  rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this

private theorem mulVec_comp_transposeEquiv (K : Type*) [Field K] (v : hookCells T.transpose l a → K) :
    ((hookShift T.transpose l a).map (Int.cast : ℤ → K) *ᵥ v) ∘ transposeEquiv T a l =
      ((hookShift T.transpose l a).submatrix (transposeEquiv T a l) (transposeEquiv T a l)).map
        (Int.cast : ℤ → K) *ᵥ (v ∘ transposeEquiv T a l) :=
  funext fun _ ↦ ((transposeEquiv T a l).sum_comp _).symm

/-- The map `J` over a field, from the readings of a triple to those of its transpose.
Its inverse is the map `J` of the transposed triple. -/
def readingShift (K : Type*) [Field K] :
    (hookCells T a l → K) ≃ₗ[K] (hookCells T.transpose l a → K) where
  toFun v := ((hookShift T a l).map (Int.cast : ℤ → K) *ᵥ v) ∘ (transposeEquiv T a l).symm
  invFun v := ((hookShift T.transpose l a).map (Int.cast : ℤ → K) *ᵥ v) ∘ transposeEquiv T a l
  map_add' v w := by rw [Matrix.mulVec_add]; rfl
  map_smul' c v := by rw [Matrix.mulVec_smul]; rfl
  left_inv v := by
    refine (mulVec_comp_transposeEquiv T a l K _).trans ?_
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.mulVec_mulVec,
      map_mul_eq_one K (hookShift_transpose_mul T a l), Matrix.one_mulVec]
  right_inv v := by
    refine (congrArg (fun w ↦ ((hookShift T a l).map (Int.cast : ℤ → K) *ᵥ w) ∘
      (transposeEquiv T a l).symm) (mulVec_comp_transposeEquiv T a l K v)).trans ?_
    rw [Matrix.mulVec_mulVec, map_mul_eq_one K (mul_eq_one_comm.mp (hookShift_transpose_mul T a l)),
      Matrix.one_mulVec, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

theorem readingShift_apply (K : Type*) [Field K] (v : hookCells T a l → K) :
    readingShift T a l K v =
      ((hookShift T a l).map (Int.cast : ℤ → K) *ᵥ v) ∘ (transposeEquiv T a l).symm := rfl

/-- The map `J` of the transposed triple is the inverse of `J`. -/
theorem readingShift_symm_apply (K : Type*) [Field K] (v : hookCells T.transpose l a → K) :
    (readingShift T a l K).symm v =
      ((hookShift T.transpose l a).map (Int.cast : ℤ → K) *ᵥ v) ∘ transposeEquiv T a l := rfl

/-- Every vector is the vector of readings of a tangent family of degree `(-a-1,l)`. -/
theorem exists_cellReading_eq (K : Type) [Field K] (f : hookCells T a l → K) :
    ∃ φ ∈ tangentFamilySector K T.diagram (-((a + 1 : ℕ) : ℤ)) l, cellReading K T a l φ = f := by
  have hsite (r : Role) (i : {i // Site (T.diagram r) (a + 1) l i}) :
      (r, (i.1, (T.diagram r).rowLen i.1 - (a + 1))) ∈ hookCells T a l :=
    mem_hookCells.mpr ((site_iff_hook_cell _ a.succ_pos).mp i.2)
  refine ⟨fun r ↦ (lowerSectorEquivSites K (T.diagram r) (a + 1) l).symm fun i ↦ f ⟨_, hsite r i⟩,
    (mem_tangentFamilySector K T.diagram _ _ _).mpr fun r ↦ ?_, funext fun ⟨⟨r, i, j⟩, hs⟩ ↦ ?_⟩
  · rw [← lowerSector_eq_homogeneousSector]
    exact Subtype.prop _
  · have h := mem_hookCells.mp hs
    have hj : j = (T.diagram r).rowLen i - (a + 1) := by
      have h₁ := arm_add_column h.1
      have h₂ := congrArg Prod.fst h.2
      simp only [hook] at h₁ h₂
      omega
    subst hj
    have hi := (site_iff_hook_cell _ a.succ_pos).mpr h
    exact congrFun ((lowerSectorEquivSites K (T.diagram r) (a + 1) l).apply_symm_apply
      fun i ↦ f ⟨_, hsite r i⟩) ⟨i, hi⟩

variable {T}

private theorem transposeFamily_mem_sector_iff (K : Type) [Field K] (u v : ℤ)
    {φ : DiagramTangentFamily K T.diagram} :
    transposeFamily K T φ ∈ tangentFamilySector K T.transpose.diagram v u ↔
      φ ∈ tangentFamilySector K T.diagram u v := by
  simp only [mem_tangentFamilySector]
  refine forall_congr' fun r ↦ ?_
  cases r <;> exact transposeTangent_mem_homogeneousSector_iff K _ u v _

/-- The map `J` takes the orthogonal complement of the readings of an LR-one triple
onto the readings of the transposed triple. -/
theorem readingShift_mem_readingSpace_iff (hOne : LR.coefficient T.left T.right T.output = 1)
    (v : hookCells T a l → ℂ) :
    readingShift T a l ℂ v ∈
        readingSpace ℂ T.transpose (graphTangentSpace T.transpose) l a ↔
      v ∈ (rowForm (cellPosition T (a := a) (l := l)) ℂ).orthogonal
        (readingSpace ℂ T (graphTangentSpace T) a l) := by
  obtain ⟨ε, hε, hform⟩ := exists_familyTraceForm_eq_rowForm ℂ
  have hε' : ε ≠ 0 := fun h ↦ by simp [h] at hε
  have key (ψ : DiagramTangentFamily ℂ T.diagram)
      (hψ : ψ ∈ tangentFamilySector ℂ T.diagram a (-((l + 1 : ℕ) : ℤ)))
      (hv : cellReading ℂ T.transpose l a (transposeFamily ℂ T ψ) = readingShift T a l ℂ v) :
      ψ ∈ graphTangentSpace T ↔ v ∈ (rowForm (cellPosition T (a := a) (l := l)) ℂ).orthogonal
        (readingSpace ℂ T (graphTangentSpace T) a l) := by
    rw [mem_graphTangentSpace_upper_iff hOne hψ, LinearMap.BilinForm.mem_orthogonal_iff]
    have h (φ) (hφ : φ ∈ graphTangentSpace T ⊓
        tangentFamilySector ℂ T.diagram (-((a + 1 : ℕ) : ℤ)) l) :=
      hform T a l φ ψ v hφ.2 hψ (by
        rw [hv, readingShift_apply, Function.comp_assoc]
        simp)
    constructor
    · rintro H _ ⟨φ, hφ, rfl⟩
      exact (mul_eq_zero.mp ((h φ hφ).symm.trans (H φ hφ))).resolve_left hε'
    · intro H φ hφ
      rw [h φ hφ, H _ ⟨φ, hφ, rfl⟩, mul_zero]
  constructor
  · rintro ⟨χ, ⟨hχ, hs⟩, hv⟩
    obtain ⟨ψ, rfl⟩ := (transposeFamily ℂ T).surjective χ
    exact (key ψ ((transposeFamily_mem_sector_iff ℂ _ _).mp hs) hv).mp
      (transposeFamily_mem_iff.mp hχ)
  · intro hv
    obtain ⟨χ, hs, hχ⟩ := exists_cellReading_eq T.transpose l a ℂ (readingShift T a l ℂ v)
    obtain ⟨ψ, rfl⟩ := (transposeFamily ℂ T).surjective χ
    exact ⟨_, ⟨transposeFamily_mem_iff.mpr
      ((key ψ ((transposeFamily_mem_sector_iff ℂ _ _).mp hs) hχ).mpr hv), hs⟩, hχ⟩

private theorem mem_readingSpace_congr {S T : DiagramTriple} (h : S = T) (x : Cell → ℂ) :
    (fun s : hookCells S a l ↦ x s) ∈ readingSpace ℂ S (graphTangentSpace S) a l ↔
      (fun s : hookCells T a l ↦ x s) ∈ readingSpace ℂ T (graphTangentSpace T) a l := by
  subst h; rfl

/-- The map `J` takes the readings of an LR-one triple onto the orthogonal complement of
the readings of the transposed triple. -/
theorem readingShift_symm_mem_readingSpace_iff
    (hOne : LR.coefficient T.left T.right T.output = 1) (w : hookCells T.transpose l a → ℂ) :
    (readingShift T a l ℂ).symm w ∈ readingSpace ℂ T (graphTangentSpace T) a l ↔
      w ∈ (rowForm (cellPosition T.transpose (a := l) (l := a)) ℂ).orthogonal
        (readingSpace ℂ T.transpose (graphTangentSpace T.transpose) l a) := by
  have hOne' : LR.coefficient T.transpose.left T.transpose.right T.transpose.output = 1 :=
    (LR.coefficient_transpose _ _ _).trans hOne
  rw [← readingShift_mem_readingSpace_iff l a hOne' w]
  let x (c : Cell) : ℂ := if h : transposeCell c ∈ hookCells T.transpose l a then
    ((hookShift T.transpose l a).map (Int.cast : ℤ → ℂ) *ᵥ w) ⟨transposeCell c, h⟩ else 0
  have h₁ : (readingShift T a l ℂ).symm w = fun s : hookCells T a l ↦ x s := by
    funext s
    change _ = dite _ _ _
    rw [dite_eq_left (transposeCell_mem.mpr s.2)]
    rfl
  have h₂ : readingShift T.transpose l a ℂ w =
      fun s : hookCells T.transpose.transpose a l ↦ x s := by
    funext s
    change _ = dite _ _ _
    rw [dite_eq_left (transposeCell_mem.mp s.2)]
    rfl
  rw [h₁, h₂]
  exact (mem_readingSpace_congr a l (transpose_transpose T) x).symm

end QtSelection.ContentRule
