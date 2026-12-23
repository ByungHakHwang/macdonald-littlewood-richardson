import QtSelection.LR.Horn.Spectra.SchubertChevalleyPivotMoves

/-!
# Ordered normalized matrices in the Grassmannian

An open pivot chart can read its normalized columns in the sorted
order. The subspace spanned by any injective Euclidean matrix depends
continuously on its entries.
-/

noncomputable section

open Topology Set
open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

variable {n p : ℕ}

/-- The normalized columns of the image plane, in increasing pivot order. -/
def grassmannianOrderedPivotMatrix (T : Finset (Fin n)) (hT : T.card = p)
    (W : Gr n p) (F : Square n) : Matrix (Fin n) (Fin p) ℂ :=
  (grassmannianPivotMatrix T W F).submatrix id (T.orderIsoOfFin hT)

theorem continuousAt_grassmannianOrderedPivotMatrix (T : Finset (Fin n)) (hT : T.card = p)
    (W : Gr n p) (F : Square n) (h : GrassmannianPivotOpen T W F) :
    ContinuousAt (fun x : Gr n p × Square n ↦ grassmannianOrderedPivotMatrix T hT x.1 x.2) (W,F) := by
  have hCont : Continuous (fun M : Matrix (Fin n) T ℂ ↦ M.submatrix id (T.orderIsoOfFin hT)) :=
    continuous_matrix fun i j ↦ continuous_id.matrix_elem i (T.orderIsoOfFin hT j)
  exact ContinuousAt.comp' (f := fun x : Gr n p × Square n ↦ grassmannianPivotMatrix T x.1 x.2)
    hCont.continuousAt (continuousAt_grassmannianPivotMatrix T W F h)

theorem grassmannianOrderedPivotMatrix_pivot (T : Finset (Fin n)) (hT : T.card = p)
    (W : Gr n p) (F : Square n) (h : GrassmannianPivotOpen T W F) :
    (grassmannianOrderedPivotMatrix T hT W F).submatrix (T.orderEmbOfFin hT) id = 1 := by
  apply Matrix.ext
  intro j k
  let e := T.orderIsoOfFin hT
  have he := congrFun (congrFun (grassmannianPivotMatrix_normalized T W F h) (e j)) (e k)
  change grassmannianPivotMatrix T W F (e j).val (e k) = (1 : Matrix T T ℂ) (e j) (e k) at he
  change grassmannianPivotMatrix T W F (e j).val (e k) = (1 : Matrix (Fin p) (Fin p) ℂ) j k
  simpa only [Matrix.one_apply, e.injective.eq_iff] using he

theorem grassmannianOrderedPivotMatrix_range (T : Finset (Fin n)) (hT : T.card = p)
    (W : Gr n p) (F : Square n) (h : GrassmannianPivotOpen T W F) :
    (grassmannianOrderedPivotMatrix T hT W F).mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin := by
  change ((grassmannianPivotMatrix T W F).submatrix id (T.orderIsoOfFin hT).toEquiv).mulVecLin.range = _
  rw [range_mulVecLin_submatrix_id_colEquiv, grassmannianPivotMatrix_range T hT W F h]

theorem grassmannianPivotOpen_of_orderedMatrix (T : Finset (Fin n)) (hT : T.card = p)
    (W : Gr n p) (F : Square n) (B : Matrix (Fin n) (Fin p) ℂ)
    (hB : B.submatrix (T.orderEmbOfFin hT) id = 1)
    (hRange : B.mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin) :
    GrassmannianPivotOpen T W F := by
  let e := (T.orderIsoOfFin hT).toEquiv
  let M := B.submatrix id e.symm
  have hNorm : M.submatrix (Subtype.val : T → Fin n) id = 1 := by
    apply Matrix.ext
    intro i j
    have he := congrFun (congrFun hB (e.symm i)) (e.symm j)
    have hi : T.orderEmbOfFin hT (e.symm i) = i.val := congrArg Subtype.val (e.apply_symm_apply i)
    change B (T.orderEmbOfFin hT (e.symm i)) (e.symm j) =
      (1 : Matrix (Fin p) (Fin p) ℂ) (e.symm i) (e.symm j) at he
    change B i.val (e.symm j) = (1 : Matrix T T ℂ) i j
    simpa only [hi, Matrix.one_apply, e.symm.injective.eq_iff] using he
  exact grassmannianPivotOpen_of_normalizedMatrix T W F M hNorm
    ((range_mulVecLin_submatrix_id_colEquiv B e.symm).trans hRange)

theorem grassmannianOrderedPivotMatrix_eq_of_normalized_range (T : Finset (Fin n)) (hT : T.card = p)
    (W : Gr n p) (F : Square n) (B : Matrix (Fin n) (Fin p) ℂ)
    (hB : B.submatrix (T.orderEmbOfFin hT) id = 1)
    (hRange : B.mulVecLin.range = (grassmannianCoordinatePlane W).map F.mulVecLin) :
    grassmannianOrderedPivotMatrix T hT W F = B := by
  have h := grassmannianPivotOpen_of_orderedMatrix T hT W F B hB hRange
  exact normalized_matrix_eq_of_range_eq (T.orderEmbOfFin hT) _ _
    (grassmannianOrderedPivotMatrix_pivot T hT W F h) hB
    ((grassmannianOrderedPivotMatrix_range T hT W F h).trans hRange.symm)

private theorem injective_schubertEuclideanMatrix (B : Matrix (Fin n) (Fin p) ℂ)
    (hB : Function.Injective B.mulVecLin) : Function.Injective (schubertEuclideanMatrix B) := by
  intro x y h
  apply WithLp.ofLp_injective
  exact hB (congrArg WithLp.ofLp h)

/-- The span of a rectangular matrix with independent columns. -/
def grassmannianOfInjectiveMatrix (B : {B : Matrix (Fin n) (Fin p) ℂ // Function.Injective B.mulVecLin}) : Gr n p :=
  GrassmannianSpace.castRank finrank_euclideanSpace_fin
    (GrassmannianSpace.ofInjectiveFrame ⟨schubertEuclideanMatrix B.val, injective_schubertEuclideanMatrix B.val B.property⟩)

@[simp] theorem grassmannianCoordinatePlane_ofInjectiveMatrix
    (B : {B : Matrix (Fin n) (Fin p) ℂ // Function.Injective B.mulVecLin}) :
    grassmannianCoordinatePlane (grassmannianOfInjectiveMatrix B) = B.val.mulVecLin.range := by
  unfold grassmannianCoordinatePlane grassmannianOfInjectiveMatrix
  rw [GrassmannianSpace.castRank_val]
  change ((schubertEuclideanMatrix B.val).toLinearMap.range).map _ = _
  ext v
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z.ofLp, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨schubertEuclideanMatrix B.val (WithLp.toLp 2 z), ⟨WithLp.toLp 2 z, rfl⟩, rfl⟩

end QtSelection.LR.Horn
