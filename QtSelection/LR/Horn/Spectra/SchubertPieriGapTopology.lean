import QtSelection.LR.Horn.Spectra.SchubertPieriPivotGaps

/-!
# Topology of the horizontal-strip pivot chart

The free entries of the smaller cell and the gap entries are recovered
by coordinate projections. The normalized matrix parametrization is
therefore a homeomorphism, with affine coordinate formulas.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

theorem continuous_pieriPivotGapMatrix (s t : Fin p → Fin n) : Continuous (pieriPivotGapMatrix s t) := by
  apply continuous_matrix
  intro k i
  by_cases h : t i < k ∧ k ≤ s i
  · simp only [pieriPivotGapMatrix, Matrix.of_apply, dite_eq_left h]
    exact continuous_apply (A := fun _ : PieriPivotGap s t ↦ ℂ) ⟨(i,k),h⟩
  · simpa only [pieriPivotGapMatrix, Matrix.of_apply, dite_eq_right h] using continuous_const

theorem continuous_pieriPivotGapShearPart (s t : Fin p → Fin n) : Continuous (pieriPivotGapShearPart s t) := by
  exact (continuous_pieriPivotGapMatrix s t).matrix_mul continuous_const

private def readPieriPivotCoordinates (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)
    (B : Matrix (Fin n) (Fin p) ℂ) :
    (SchubertFreeEntry T → ℂ) × (PieriPivotGap s (T.orderEmbOfFin hT) → ℂ) :=
  ((fun u ↦ B u.val.1 ((T.orderIsoOfFin hT).symm u.val.2)), (fun u ↦ B u.val.2 u.val.1))

private theorem continuous_readPieriPivotCoordinates (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n) :
    Continuous (readPieriPivotCoordinates T hT s) :=
  (continuous_pi fun u : SchubertFreeEntry T ↦
    continuous_id.matrix_elem u.val.1 ((T.orderIsoOfFin hT).symm u.val.2)).prodMk
    (continuous_pi fun u : PieriPivotGap s (T.orderEmbOfFin hT) ↦ continuous_id.matrix_elem u.val.2 u.val.1)

private theorem read_normalizedPieriPivotEquiv (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)
    (hs : StrictMono s) (hLe : ∀ i, T.orderEmbOfFin hT i ≤ s i)
    (hSep : ∀ i j, i < j → s i < T.orderEmbOfFin hT j)
    (x : (SchubertFreeEntry T → ℂ) × (PieriPivotGap s (T.orderEmbOfFin hT) → ℂ)) :
    readPieriPivotCoordinates T hT s (normalizedPieriPivotEquiv T hT s hs hLe hSep x).val = x := by
  let t := T.orderEmbOfFin hT
  let e := T.orderIsoOfFin hT
  let B := (schubertCellMatrix T x.1).submatrix id e + pieriPivotGapMatrix s t x.2
  change readPieriPivotCoordinates T hT s B = x
  apply Prod.ext
  · funext u
    let i := e.symm u.val.2
    let j := u.val.1
    have hi : e i = u.val.2 := e.apply_symm_apply _
    have hBelow : j < t i := by
      change j < (e i).val
      exact hi.symm ▸ u.property.2
    have hGap : ¬ (t i < j ∧ j ≤ s i) := fun h ↦ hBelow.not_ge h.1.le
    change schubertCellMatrix T x.1 j (e i) + (if h : t i < j ∧ j ≤ s i then x.2 ⟨(i,j),h⟩ else 0) = x.1 u
    rw [dite_eq_right hGap, add_zero, hi, schubertCellMatrix_free]
  · funext u
    let i := u.val.1
    let j := u.val.2
    change schubertCellMatrix T x.1 j (e i) + (if h : t i < j ∧ j ≤ s i then x.2 ⟨(i,j),h⟩ else 0) = x.2 u
    rw [schubertCellMatrix_above T x.1 (e i) j u.property.1, dite_eq_left u.property, zero_add]

/-- A separated horizontal pivot chart is homeomorphic to the product
of its smaller-cell coordinate space with the gap coordinate space. -/
def normalizedPieriPivotHomeomorph (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)
    (hs : StrictMono s) (hLe : ∀ i, T.orderEmbOfFin hT i ≤ s i)
    (hSep : ∀ i j, i < j → s i < T.orderEmbOfFin hT j) :
    ((SchubertFreeEntry T → ℂ) × (PieriPivotGap s (T.orderEmbOfFin hT) → ℂ)) ≃ₜ
      {B : Matrix (Fin n) (Fin p) ℂ // B.submatrix (T.orderEmbOfFin hT) id = 1 ∧
        CoordinateHeadSchubertIncidence (Finset.univ.image s) B.mulVecLin.range} := by
  let e := normalizedPieriPivotEquiv T hT s hs hLe hSep
  have hCell : Continuous (fun a : SchubertFreeEntry T → ℂ ↦
      (schubertCellMatrix T a).submatrix id (T.orderIsoOfFin hT)) :=
    continuous_matrix fun i j ↦ (continuous_schubertCellMatrix T).matrix_elem i (T.orderIsoOfFin hT j)
  have hForward : Continuous e :=
    ((hCell.comp continuous_fst).add ((continuous_pieriPivotGapMatrix s _).comp continuous_snd)).subtype_mk _
  have hBack : Continuous e.symm := by
    apply ((continuous_readPieriPivotCoordinates T hT s).comp continuous_subtype_val).congr
    intro y
    have h := read_normalizedPieriPivotEquiv T hT s hs hLe hSep (e.symm y)
    change readPieriPivotCoordinates T hT s (e (e.symm y)).val = e.symm y at h
    rw [e.apply_symm_apply] at h
    exact h
  exact { toEquiv := e, continuous_toFun := hForward, continuous_invFun := hBack }

theorem normalizedPieriPivotHomeomorph_apply_val (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)
    (hs : StrictMono s) (hLe : ∀ i, T.orderEmbOfFin hT i ≤ s i)
    (hSep : ∀ i j, i < j → s i < T.orderEmbOfFin hT j)
    (x : (SchubertFreeEntry T → ℂ) × (PieriPivotGap s (T.orderEmbOfFin hT) → ℂ)) :
    (normalizedPieriPivotHomeomorph T hT s hs hLe hSep x).val =
      (schubertCellMatrix T x.1).submatrix id (T.orderIsoOfFin hT) +
        pieriPivotGapMatrix s (T.orderEmbOfFin hT) x.2 := rfl

/-- The inverse gap coordinates are the entries in the gap positions. -/
theorem normalizedPieriPivotHomeomorph_symm_snd (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)
    (hs : StrictMono s) (hLe : ∀ i, T.orderEmbOfFin hT i ≤ s i)
    (hSep : ∀ i j, i < j → s i < T.orderEmbOfFin hT j)
    (B : {B : Matrix (Fin n) (Fin p) ℂ // B.submatrix (T.orderEmbOfFin hT) id = 1 ∧
        CoordinateHeadSchubertIncidence (Finset.univ.image s) B.mulVecLin.range}) :
    ((normalizedPieriPivotHomeomorph T hT s hs hLe hSep).symm B).2 = fun u ↦ B.val u.val.2 u.val.1 := by
  let e := normalizedPieriPivotEquiv T hT s hs hLe hSep
  have h := read_normalizedPieriPivotEquiv T hT s hs hLe hSep (e.symm B)
  change readPieriPivotCoordinates T hT s (e (e.symm B)).val = e.symm B at h
  rw [e.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

end QtSelection.LR.Horn
