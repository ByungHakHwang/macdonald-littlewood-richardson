import QtSelection.LR.Horn.Spectra.SchubertChevalleyImplicitChart
import QtSelection.LR.Horn.Spectra.SchubertChevalleyPivotMoves
import QtSelection.LR.Horn.Spectra.SchubertExactIncidenceHomeomorph
import QtSelection.LR.Horn.Spectra.SchubertCellColumnPolynomial

/-!
# A frame chart for a Schubert locus near a one-box cover

The weak larger Schubert locus, restricted to the pivot chart of the
smaller cell, is parameterized by the exact smaller incidence and one
scalar transvection. Both directions are continuous.
-/

noncomputable section

open Topology
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Gr (n r : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) r
private abbrev FrameTuple (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

variable {n p : ℕ}

/-- The ordered slots in one adjacent pivot change. -/
structure SchubertAdjacentPivot (T S : Finset (Fin n)) (p : ℕ) where
  smallCard : T.card = p
  largeCard : S.card = p
  pivot : Fin p
  adjacent : ((S.orderEmbOfFin largeCard) pivot).val = ((T.orderEmbOfFin smallCard) pivot).val + 1
  unchanged : ∀ j, j ≠ pivot → (S.orderEmbOfFin largeCard) j = (T.orderEmbOfFin smallCard) j
  separated : ∀ j k, j < k → (S.orderEmbOfFin largeCard) j < (T.orderEmbOfFin smallCard) k

namespace SchubertAdjacentPivot

variable {T S : Finset (Fin n)} (d : SchubertAdjacentPivot T S p)

abbrev s := S.orderEmbOfFin d.largeCard
abbrev t := T.orderEmbOfFin d.smallCard

theorem lt_pivot : d.t d.pivot < d.s d.pivot := by
  change (d.t d.pivot).val < (d.s d.pivot).val
  rw [d.adjacent]
  exact Nat.lt_succ_self _

theorem avoid_pivot (j : Fin p) : d.t j ≠ d.s d.pivot := by
  rcases lt_trichotomy j d.pivot with h | rfl | h
  · exact ((d.t.strictMono h).trans d.lt_pivot).ne
  · exact d.lt_pivot.ne
  · exact (d.separated _ _ h).ne.symm

/-- The normalized image frame in the ordered small pivots. -/
def matrix (W : Gr n p) (F : Square n) : Matrix (Fin n) (Fin p) ℂ :=
  (grassmannianPivotMatrix T W F).submatrix id (T.orderIsoOfFin d.smallCard)

theorem continuousAt_matrix (W : Gr n p) (F : Square n) (h : GrassmannianPivotOpen T W F) :
    ContinuousAt (fun x : Gr n p × Square n ↦ d.matrix x.1 x.2) (W,F) := by
  have hCont : Continuous (fun M : Matrix (Fin n) T ℂ ↦ M.submatrix id (T.orderIsoOfFin d.smallCard)) :=
    continuous_matrix fun i j ↦ continuous_id.matrix_elem i _
  exact ContinuousAt.comp' (f := fun x : Gr n p × Square n ↦ grassmannianPivotMatrix T x.1 x.2)
    hCont.continuousAt (continuousAt_grassmannianPivotMatrix T W F h)

theorem matrix_pivot (W : Gr n p) (F : Square n) (h : GrassmannianPivotOpen T W F) :
    (d.matrix W F).submatrix d.t id = 1 := by
  apply Matrix.ext
  intro j k
  let e := T.orderIsoOfFin d.smallCard
  have he := congrFun (congrFun (grassmannianPivotMatrix_normalized T W F h) (e j)) (e k)
  change grassmannianPivotMatrix T W F (e j).val (e k) = (1 : Matrix T T ℂ) (e j) (e k) at he
  change grassmannianPivotMatrix T W F (e j).val (e k) = (1 : Matrix (Fin p) (Fin p) ℂ) j k
  simpa only [Matrix.one_apply, e.injective.eq_iff] using he

theorem matrix_range (W : Gr n p) (F : Square n) (h : GrassmannianPivotOpen T W F) :
    (d.matrix W F).mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin := by
  change ((grassmannianPivotMatrix T W F).submatrix id (T.orderIsoOfFin d.smallCard).toEquiv).mulVecLin.range = _
  rw [range_mulVecLin_submatrix_id_colEquiv, grassmannianPivotMatrix_range T d.smallCard W F h]

theorem pivotOpen_of_matrix (W : Gr n p) (F : Square n) (B : Matrix (Fin n) (Fin p) ℂ)
    (hB : B.submatrix d.t id = 1) (hRange : B.mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin) :
    GrassmannianPivotOpen T W F := by
  let e := (T.orderIsoOfFin d.smallCard).toEquiv
  let M := B.submatrix id e.symm
  have hNorm : M.submatrix (Subtype.val : T → Fin n) id = 1 := by
    apply Matrix.ext
    intro i j
    have he := congrFun (congrFun hB (e.symm i)) (e.symm j)
    have hi : d.t (e.symm i) = i.val := congrArg Subtype.val (e.apply_symm_apply i)
    change B (d.t (e.symm i)) (e.symm j) = (1 : Matrix (Fin p) (Fin p) ℂ) (e.symm i) (e.symm j) at he
    change B i.val (e.symm j) = (1 : Matrix T T ℂ) i j
    simpa only [hi, Matrix.one_apply, e.symm.injective.eq_iff] using he
  exact grassmannianPivotOpen_of_normalizedMatrix T W F M hNorm
    ((range_mulVecLin_submatrix_id_colEquiv B e.symm).trans hRange)

theorem matrix_eq_of_normalized_range (W : Gr n p) (F : Square n) (B : Matrix (Fin n) (Fin p) ℂ)
    (hB : B.submatrix d.t id = 1) (hRange : B.mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin) :
    d.matrix W F = B := by
  have h := d.pivotOpen_of_matrix W F B hB hRange
  exact normalized_matrix_eq_of_range_eq d.t _ _ (d.matrix_pivot W F h) hB ((d.matrix_range W F h).trans hRange.symm)

theorem support_of_exact (W : Gr n p) (F : Square n)
    (h : flagPosition ((grassmannianCoordinatePlane W).map F.mulVecLin) (coordinateHead n) = T) :
    ∀ i k, d.t i < k → d.matrix W F k i = 0 := by
  have hOpen : GrassmannianPivotOpen T W F := projectedPivotRead_surjective T W F h
  have hWeak : CoordinateHeadSchubertIncidence T (d.matrix W F).mulVecLin.range := by
    intro a ha
    rw [finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead a ha,
      d.matrix_range W F hOpen, h]
  have hWeak' : CoordinateHeadSchubertIncidence (Finset.univ.image d.t) (d.matrix W F).mulVecLin.range :=
    Eq.mpr (congrArg (fun J ↦ CoordinateHeadSchubertIncidence J (d.matrix W F).mulVecLin.range)
      (image_orderEmbOfFin_univ T d.smallCard)) hWeak
  exact (coordinateHeadSchubertIncidence_iff_normalized_column_support d.t d.t d.t.strictMono
    (fun _ _ hij ↦ d.t.strictMono hij) _ (d.matrix_pivot W F hOpen)).mp hWeak'

theorem lifted_shape (W : Gr n p) (F : Square n)
    (h : flagPosition ((grassmannianCoordinatePlane W).map F.mulVecLin) (coordinateHead n) = T) (c : ℂ) :
    let F' := Matrix.transvection (d.s d.pivot) (d.t d.pivot) c * F
    GrassmannianPivotOpen T W F' ∧ CoordinateHeadSchubertIncidence S
      ((grassmannianCoordinatePlane W).map F'.mulVecLin) ∧ d.matrix W F' (d.s d.pivot) d.pivot = c := by
  let a := d.s d.pivot
  let b := d.t d.pivot
  let X := Matrix.transvection a b c * d.matrix W F
  have hOpen : GrassmannianPivotOpen T W F := projectedPivotRead_surjective T W F h
  have hX : X.submatrix d.t id = 1 :=
    (transvection_preserves_pivot_block d.s d.t d.pivot d.avoid_pivot _ _).trans (d.matrix_pivot W F hOpen)
  have hRange : X.mulVecLin.range = (grassmannianCoordinatePlane W).map (Matrix.transvection a b c * F).mulVecLin := by
    rw [range_mulVecLin_mul, d.matrix_range W F hOpen, Matrix.mulVecLin_mul, Submodule.map_comp]
  refine ⟨d.pivotOpen_of_matrix W _ X hX hRange, ?_, ?_⟩
  · rw [← hRange, ← image_orderEmbOfFin_univ S d.largeCard]
    exact (coordinateHeadSchubertIncidence_iff_normalized_column_support d.s d.t d.s.strictMono d.separated X hX).mpr
      (transvection_preserves_larger_column_support d.s d.t d.pivot d.lt_pivot d.unchanged _
        (d.matrix_pivot W F hOpen) (d.support_of_exact W F h) c)
  · rw [d.matrix_eq_of_normalized_range W _ X hX hRange]
    change (Matrix.transvection a b c * d.matrix W F) a d.pivot = c
    rw [Matrix.transvection_mul_apply_same, d.support_of_exact W F h d.pivot a d.lt_pivot]
    have hUnit := congrFun (congrFun (d.matrix_pivot W F hOpen) d.pivot) d.pivot
    change d.matrix W F b d.pivot = (1 : Matrix (Fin p) (Fin p) ℂ) d.pivot d.pivot at hUnit
    rw [hUnit, Matrix.one_apply_eq, zero_add, mul_one]

theorem lowered_shape (W : Gr n p) (F : Square n) (hOpen : GrassmannianPivotOpen T W F)
    (h : CoordinateHeadSchubertIncidence S ((grassmannianCoordinatePlane W).map F.mulVecLin)) :
    let c := d.matrix W F (d.s d.pivot) d.pivot
    flagPosition ((grassmannianCoordinatePlane W).map
      (Matrix.transvection (d.s d.pivot) (d.t d.pivot) (-c) * F).mulVecLin) (coordinateHead n) = T := by
  let X := d.matrix W F
  let c := X (d.s d.pivot) d.pivot
  let Y := Matrix.transvection (d.s d.pivot) (d.t d.pivot) (-c) * X
  have hX := d.matrix_pivot W F hOpen
  have hWeak : CoordinateHeadSchubertIncidence (Finset.univ.image d.s) X.mulVecLin.range := by
    rw [d.matrix_range W F hOpen, image_orderEmbOfFin_univ S d.largeCard]
    exact h
  have hSupport := (coordinateHeadSchubertIncidence_iff_normalized_column_support d.s d.t d.s.strictMono d.separated X hX).mp hWeak
  have hFlag := flagPosition_range_of_normalized_column_support T d.smallCard Y
    ((transvection_preserves_pivot_block d.s d.t d.pivot d.avoid_pivot X (-c)).trans hX)
    (transvection_subtract_pivotEntry_support d.s d.t d.pivot d.adjacent d.unchanged X hX hSupport)
  rw [show Y.mulVecLin.range = _ from range_mulVecLin_mul _ _, d.matrix_range W F hOpen,
    ← Submodule.map_comp, ← Matrix.mulVecLin_mul] at hFlag
  exact hFlag

end SchubertAdjacentPivot

variable {ρ : Type*} [DecidableEq ρ]

/-- Act by a row transvection on one frame of a tuple. -/
def schubertTransvectFrameTuple (j₀ : ρ) (a b : Fin n) (c : ℂ) (x : FrameTuple ρ n) : FrameTuple ρ n :=
  fun u ↦ if u.1 = j₀ then (Matrix.transvection a b c * parameterFrameMatrix x u.1) u.2.1 u.2.2 else x u

theorem parameterFrameMatrix_schubertTransvectFrameTuple_eq (j₀ : ρ) (a b : Fin n) (c : ℂ) (x : FrameTuple ρ n) :
    parameterFrameMatrix (schubertTransvectFrameTuple j₀ a b c x) j₀ = Matrix.transvection a b c * parameterFrameMatrix x j₀ := by
  apply Matrix.ext
  intro i k
  simp [parameterFrameMatrix, schubertTransvectFrameTuple]

theorem parameterFrameMatrix_schubertTransvectFrameTuple_ne (j₀ j : ρ) (hj : j ≠ j₀)
    (a b : Fin n) (c : ℂ) (x : FrameTuple ρ n) :
    parameterFrameMatrix (schubertTransvectFrameTuple j₀ a b c x) j = parameterFrameMatrix x j := by
  apply Matrix.ext
  intro i k
  simp [parameterFrameMatrix, schubertTransvectFrameTuple, hj]

private theorem continuous_schubertTransvectFrameTuple (j₀ : ρ) (a b : Fin n) :
    Continuous (fun z : ℂ × FrameTuple ρ n ↦ schubertTransvectFrameTuple j₀ a b z.1 z.2) := by
  apply continuous_pi
  rintro ⟨j,i,k⟩
  by_cases hj : j = j₀
  · simp only [schubertTransvectFrameTuple, ite_eq_left hj]
    have hT : Continuous (fun z : ℂ × FrameTuple ρ n ↦ Matrix.transvection a b z.1) := by
      apply continuous_matrix
      intro u v
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      split <;> fun_prop
    exact (hT.matrix_mul (continuous_matrix fun u v ↦ (continuous_apply (j,u,v)).comp continuous_snd)).matrix_elem i k
  · exact (continuous_apply (j,i,k)).comp continuous_snd |>.congr (fun z ↦ by simp [schubertTransvectFrameTuple, hj])

private theorem schubertTransvectFrameTuple_cancel (j₀ : ρ) (a b : Fin n) (h : a ≠ b) (c : ℂ)
    (x : FrameTuple ρ n) : schubertTransvectFrameTuple j₀ a b (-c) (schubertTransvectFrameTuple j₀ a b c x) = x := by
  funext u
  obtain ⟨j,i,k⟩ := u
  by_cases hj : j = j₀
  · subst j
    have hF : parameterFrameMatrix (schubertTransvectFrameTuple j₀ a b (-c)
        (schubertTransvectFrameTuple j₀ a b c x)) j₀ = parameterFrameMatrix x j₀ := by
      rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq j₀ a b (-c),
        parameterFrameMatrix_schubertTransvectFrameTuple_eq j₀ a b c, ← Matrix.mul_assoc,
        Matrix.transvection_mul_transvection_same _ _ h, neg_add_cancel, Matrix.transvection_zero, Matrix.one_mul]
    exact congrFun (congrFun hF i) k
  · simp [schubertTransvectFrameTuple, hj]

private theorem invertible_schubertTransvectFrameTuple (j₀ : ρ) (a b : Fin n) (h : a ≠ b) (c : ℂ)
    (x : FrameTuple ρ n) (hx : ∀ j, (parameterFrameMatrix x j).det ≠ 0) :
    ∀ j, (parameterFrameMatrix (schubertTransvectFrameTuple j₀ a b c x) j).det ≠ 0 := by
  intro j
  by_cases hj : j = j₀
  · subst j
    rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ h, one_mul]
    exact hx j₀
  · rw [parameterFrameMatrix_schubertTransvectFrameTuple_ne j₀ j hj]
    exact hx j

/-- The larger weak condition, in the pivot chart of the smaller cell
and at exact positions for all other frames. -/
abbrev SchubertAdjacentFrameIncidence (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n)) (j₀ : ρ)
    {S : Finset (Fin n)} (_ : SchubertAdjacentPivot (K j₀) S p) :=
  {z : Gr n p × FrameTuple ρ n //
    (∀ j, (parameterFrameMatrix z.2 j).det ≠ 0) ∧
    flagPosition (grassmannianCoordinatePlane z.1) (coordinateHead n) = S₀ ∧
    (∀ j, j ≠ j₀ → flagPosition ((grassmannianCoordinatePlane z.1).map (parameterFrameMatrix z.2 j).mulVecLin)
      (coordinateHead n) = K j) ∧ CoordinateHeadSchubertIncidence S
      ((grassmannianCoordinatePlane z.1).map (parameterFrameMatrix z.2 j₀).mulVecLin) ∧
    GrassmannianPivotOpen (K j₀) z.1 (parameterFrameMatrix z.2 j₀)}

variable (S₀ : Finset (Fin n)) (K : ρ → Finset (Fin n)) (j₀ : ρ)
variable {S : Finset (Fin n)} (d : SchubertAdjacentPivot (K j₀) S p)

private def liftAdjacentFrameIncidence (z : SchubertExactIncidence S₀ K p × ℂ) :
    SchubertAdjacentFrameIncidence S₀ K j₀ d := by
  let a := d.s d.pivot
  let b := d.t d.pivot
  let x := schubertTransvectFrameTuple j₀ a b z.2 z.1.val.2
  have hLift := d.lifted_shape z.1.val.1 (parameterFrameMatrix z.1.val.2 j₀) (z.1.property.2.2 j₀) z.2
  refine ⟨(z.1.val.1, x), invertible_schubertTransvectFrameTuple j₀ a b d.lt_pivot.ne.symm z.2 _ z.1.property.1,
    z.1.property.2.1, ?_, ?_, ?_⟩
  · intro j hj
    rw [parameterFrameMatrix_schubertTransvectFrameTuple_ne j₀ j hj]
    exact z.1.property.2.2 j
  · rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq]
    exact hLift.2.1
  · rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq]
    exact hLift.1

private def lowerAdjacentFrameIncidence (z : SchubertAdjacentFrameIncidence S₀ K j₀ d) :
    SchubertExactIncidence S₀ K p × ℂ := by
  let a := d.s d.pivot
  let b := d.t d.pivot
  let c := d.matrix z.val.1 (parameterFrameMatrix z.val.2 j₀) a d.pivot
  let x := schubertTransvectFrameTuple j₀ a b (-c) z.val.2
  refine ⟨⟨(z.val.1,x), invertible_schubertTransvectFrameTuple j₀ a b d.lt_pivot.ne.symm (-c) _ z.property.1,
    z.property.2.1, ?_⟩, c⟩
  intro j
  by_cases hj : j = j₀
  · subst j
    rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq]
    exact d.lowered_shape z.val.1 (parameterFrameMatrix z.val.2 j₀) z.property.2.2.2.2 z.property.2.2.2.1
  · rw [parameterFrameMatrix_schubertTransvectFrameTuple_ne j₀ j hj]
    exact z.property.2.2.1 j hj

/-- Adjacent pivot coordinates give an actual homeomorphism over the
weak larger locus with its remaining positions fixed. -/
def schubertAdjacentFrameIncidenceHomeomorph :
    SchubertExactIncidence S₀ K p × ℂ ≃ₜ SchubertAdjacentFrameIncidence S₀ K j₀ d := by
  let a := d.s d.pivot
  let b := d.t d.pivot
  have hab : a ≠ b := d.lt_pivot.ne.symm
  let f := liftAdjacentFrameIncidence S₀ K j₀ d
  let g := lowerAdjacentFrameIncidence S₀ K j₀ d
  have hLeft : Function.LeftInverse g f := by
    intro z
    have he : (g (f z)).2 = z.2 := by
      change d.matrix z.1.val.1 (parameterFrameMatrix (schubertTransvectFrameTuple j₀ a b z.2 z.1.val.2) j₀) a d.pivot = z.2
      rw [parameterFrameMatrix_schubertTransvectFrameTuple_eq]
      exact (d.lifted_shape z.1.val.1 (parameterFrameMatrix z.1.val.2 j₀) (z.1.property.2.2 j₀) z.2).2.2
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) he
    change schubertTransvectFrameTuple j₀ a b (-(g (f z)).2)
      (schubertTransvectFrameTuple j₀ a b z.2 z.1.val.2) = z.1.val.2
    rw [he, schubertTransvectFrameTuple_cancel j₀ a b hab]
  have hRight : Function.RightInverse g f := by
    intro z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change schubertTransvectFrameTuple j₀ a b (g z).2 (schubertTransvectFrameTuple j₀ a b (-(g z).2) z.val.2) = z.val.2
    simpa only [neg_neg] using schubertTransvectFrameTuple_cancel j₀ a b hab (-(g z).2) z.val.2
  have hForward : Continuous f := by
    have hp : Continuous (fun z : SchubertExactIncidence S₀ K p × ℂ ↦ z.1.val.1) :=
      (continuous_fst.comp continuous_subtype_val).comp continuous_fst
    have hx : Continuous (fun z : SchubertExactIncidence S₀ K p × ℂ ↦ z.1.val.2) :=
      (continuous_snd.comp continuous_subtype_val).comp continuous_fst
    exact (hp.prodMk ((continuous_schubertTransvectFrameTuple j₀ a b).comp
      (continuous_snd.prodMk hx))).subtype_mk _
  have hCoord : Continuous (fun z : SchubertAdjacentFrameIncidence S₀ K j₀ d ↦ (g z).2) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hMatrix := d.continuousAt_matrix z.val.1 (parameterFrameMatrix z.val.2 j₀) z.property.2.2.2.2
    have hInput : Continuous (fun z : SchubertAdjacentFrameIncidence S₀ K j₀ d ↦
        (z.val.1, parameterFrameMatrix z.val.2 j₀)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_matrix fun i k ↦ (continuous_apply (j₀,i,k)).comp (continuous_snd.comp continuous_subtype_val))
    have hEval : ContinuousAt (fun M : Matrix (Fin n) (Fin p) ℂ ↦ M a d.pivot)
        (d.matrix z.val.1 (parameterFrameMatrix z.val.2 j₀)) :=
      (continuous_id.matrix_elem (R := ℂ) a d.pivot).continuousAt
    exact ContinuousAt.comp' (f := fun t : SchubertAdjacentFrameIncidence S₀ K j₀ d ↦
      d.matrix t.val.1 (parameterFrameMatrix t.val.2 j₀)) hEval
      (ContinuousAt.comp' (f := fun t : SchubertAdjacentFrameIncidence S₀ K j₀ d ↦
        (t.val.1, parameterFrameMatrix t.val.2 j₀)) hMatrix hInput.continuousAt)
  have hOriginal : Continuous (fun z : SchubertAdjacentFrameIncidence S₀ K j₀ d ↦ (g z).1) := by
    have hW : Continuous (fun z : SchubertAdjacentFrameIncidence S₀ K j₀ d ↦ z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hx : Continuous (fun z : SchubertAdjacentFrameIncidence S₀ K j₀ d ↦ z.val.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (hW.prodMk ((continuous_schubertTransvectFrameTuple j₀ a b).comp
      (hCoord.neg.prodMk hx))).subtype_mk _
  have hBackward : Continuous g := hOriginal.prodMk hCoord
  exact {
    toFun := f
    invFun := g
    left_inv := hLeft
    right_inv := hRight
    continuous_toFun := hForward
    continuous_invFun := hBackward }

end QtSelection.LR.Horn
