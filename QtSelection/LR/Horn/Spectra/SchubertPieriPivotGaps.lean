import QtSelection.LR.Horn.Spectra.SchubertChevalleyPivotMoves

/-!
# Pivot gaps in a horizontal Pieri chart

The gap from each smaller pivot to its upper endpoint gives independent
extra coordinates. Separation of the intervals keeps the new rows away
from the pivot rows and makes their combined shear square-zero off the
identity.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Matrix entries between a normalized pivot and its larger endpoint. -/
abbrev PieriPivotGap (s t : Fin p → Fin n) :=
  {u : Fin p × Fin n // t u.1 < u.2 ∧ u.2 ≤ s u.1}

theorem card_pieriPivotGap (s t : Fin p → Fin n) :
    Fintype.card (PieriPivotGap s t) = ∑ i : Fin p, ((s i).val - (t i).val) := by
  let e : PieriPivotGap s t ≃ Σ i : Fin p, (Finset.Ioc (t i) (s i) : Type) :=
    { toFun := fun u ↦ ⟨u.val.1, ⟨u.val.2, Finset.mem_Ioc.mpr u.property⟩⟩
      invFun := fun u ↦ ⟨(u.1, u.2.val), Finset.mem_Ioc.mp u.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact (Fintype.card_coe (Finset.Ioc (t i) (s i))).trans (Fin.card_Ioc _ _)

/-- Fill the pivot gaps using the prescribed scalars, and put zero in all
other entries. -/
def pieriPivotGapMatrix (s t : Fin p → Fin n) (z : PieriPivotGap s t → ℂ) : Matrix (Fin n) (Fin p) ℂ :=
  Matrix.of fun k i ↦ if h : t i < k ∧ k ≤ s i then z ⟨(i,k), h⟩ else 0

private def readPivotRows (t : Fin p → Fin n) : Matrix (Fin p) (Fin n) ℂ :=
  (1 : Matrix (Fin n) (Fin n) ℂ).submatrix t id

private theorem readPivotRows_mul {κ : Type*} (t : Fin p → Fin n) (B : Matrix (Fin n) κ ℂ) :
    readPivotRows t * B = B.submatrix t id := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  change ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) (t i) k * B k j = _
  rw [Finset.sum_eq_single (t i)]
  · simp
  · intro k _ hk
    rw [Matrix.one_apply_ne hk.symm, zero_mul]
  · simp

private theorem pieriPivotGapMatrix_pivot_rows (s t : Fin p → Fin n) (ht : StrictMono t)
    (hSep : ∀ i j, i < j → s i < t j) (z : PieriPivotGap s t → ℂ) :
    (pieriPivotGapMatrix s t z).submatrix t id = 0 := by
  apply Matrix.ext
  intro j i
  change (if h : t i < t j ∧ t j ≤ s i then z ⟨(i,t j),h⟩ else 0) = 0
  apply dite_eq_right
  rintro ⟨hij, hle⟩
  exact (hSep i j (ht.lt_iff_lt.mp hij)).not_ge hle

/-- The gap variables act by a simultaneous shear on the ambient plane. -/
def pieriPivotGapShearPart (s t : Fin p → Fin n) (z : PieriPivotGap s t → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  pieriPivotGapMatrix s t z * readPivotRows t

theorem pieriPivotGapShearPart_sq_zero (s t : Fin p → Fin n) (ht : StrictMono t)
    (hSep : ∀ i j, i < j → s i < t j) (z : PieriPivotGap s t → ℂ) :
    pieriPivotGapShearPart s t z * pieriPivotGapShearPart s t z = 0 := by
  rw [pieriPivotGapShearPart, Matrix.mul_assoc, ← Matrix.mul_assoc (readPivotRows t), readPivotRows_mul,
    pieriPivotGapMatrix_pivot_rows s t ht hSep z, Matrix.zero_mul, Matrix.mul_zero]

theorem pieriPivotGapShear_inverse (s t : Fin p → Fin n) (ht : StrictMono t)
    (hSep : ∀ i j, i < j → s i < t j) (z : PieriPivotGap s t → ℂ) :
    (1 + pieriPivotGapShearPart s t z) * (1 - pieriPivotGapShearPart s t z) = 1 ∧
    (1 - pieriPivotGapShearPart s t z) * (1 + pieriPivotGapShearPart s t z) = 1 := by
  have hZero := pieriPivotGapShearPart_sq_zero s t ht hSep z
  constructor
  · rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hZero, sub_zero, sub_add_cancel]
  · rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hZero, sub_zero, sub_add_cancel]

theorem pieriPivotGapShear_mul_of_normalized (s t : Fin p → Fin n) (z : PieriPivotGap s t → ℂ)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix t id = 1) :
    (1 + pieriPivotGapShearPart s t z) * B = B + pieriPivotGapMatrix s t z := by
  rw [Matrix.add_mul, Matrix.one_mul, pieriPivotGapShearPart, Matrix.mul_assoc, readPivotRows_mul, hB, Matrix.mul_one]

/-- A normalized matrix in the larger Schubert locus factors as a matrix
of the smaller cell and the independent shear in the pivot gaps. -/
theorem exists_pieriPivotGapShear_of_normalized_incidence (T : Finset (Fin n)) (hT : T.card = p)
    (s : Fin p → Fin n) (hs : StrictMono s) (hSep : ∀ i j, i < j → s i < T.orderEmbOfFin hT j)
    (B : Matrix (Fin n) (Fin p) ℂ) (hB : B.submatrix (T.orderEmbOfFin hT) id = 1)
    (hInc : CoordinateHeadSchubertIncidence (Finset.univ.image s) B.mulVecLin.range) :
    ∃ (a : SchubertFreeEntry T → ℂ) (z : PieriPivotGap s (T.orderEmbOfFin hT) → ℂ),
      B = (1 + pieriPivotGapShearPart s (T.orderEmbOfFin hT) z) *
        (schubertCellMatrix T a).submatrix id (T.orderIsoOfFin hT) := by
  let t := T.orderEmbOfFin hT
  let z (u : PieriPivotGap s t) := B u.val.2 u.val.1
  let D := B - pieriPivotGapMatrix s t z
  have hSupport := (coordinateHeadSchubertIncidence_iff_normalized_column_support s t hs hSep B hB).mp hInc
  have hNorm : D.submatrix t id = 1 := by
    change B.submatrix t id - (pieriPivotGapMatrix s t z).submatrix t id = 1
    rw [show B.submatrix t id = 1 from hB,
      pieriPivotGapMatrix_pivot_rows s t t.strictMono hSep z, sub_zero]
  have hD (i : Fin p) (k : Fin n) (hAbove : t i < k) : D k i = 0 := by
    change B k i - (if h : t i < k ∧ k ≤ s i then z ⟨(i,k),h⟩ else 0) = 0
    by_cases hk : k ≤ s i
    · rw [dite_eq_left ⟨hAbove, hk⟩]
      exact sub_self _
    · rw [dite_eq_right (fun h ↦ hk h.2), hSupport i k (lt_of_not_ge hk), sub_zero]
  obtain ⟨a, ha⟩ := exists_eq_schubertCellColumns_of_normalized_support T hT D hNorm hD
  refine ⟨a, z, ?_⟩
  rw [← ha, pieriPivotGapShear_mul_of_normalized s t z D hNorm]
  exact (sub_add_cancel _ _).symm

private theorem schubertCellColumns_normalized (T : Finset (Fin n)) (hT : T.card = p)
    (a : SchubertFreeEntry T → ℂ) :
    ((schubertCellMatrix T a).submatrix id (T.orderIsoOfFin hT)).submatrix (T.orderEmbOfFin hT) id = 1 := by
  let e := T.orderIsoOfFin hT
  apply Matrix.ext
  intro i j
  change schubertCellMatrix T a (e i).val (e j) = (1 : Matrix (Fin p) (Fin p) ℂ) i j
  rw [schubertCellMatrix_pivot, Matrix.one_apply, Pi.single_apply]
  by_cases h : i = j
  · subst j; simp
  · have h' : e i ≠ e j := fun he ↦ h (e.injective he)
    simp [h, h']

/-- The normalized pivot chart has independent smaller-cell and gap
coordinates whenever the pivot intervals are separated. -/
def normalizedPieriPivotEquiv (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)
    (hs : StrictMono s) (hLe : ∀ i, T.orderEmbOfFin hT i ≤ s i)
    (hSep : ∀ i j, i < j → s i < T.orderEmbOfFin hT j) :
    ((SchubertFreeEntry T → ℂ) × (PieriPivotGap s (T.orderEmbOfFin hT) → ℂ)) ≃
      {B : Matrix (Fin n) (Fin p) ℂ // B.submatrix (T.orderEmbOfFin hT) id = 1 ∧
        CoordinateHeadSchubertIncidence (Finset.univ.image s) B.mulVecLin.range} := by
  let t := T.orderEmbOfFin hT
  let e := T.orderIsoOfFin hT
  let C (a : SchubertFreeEntry T → ℂ) := (schubertCellMatrix T a).submatrix id e
  let M (z : PieriPivotGap s t → ℂ) := pieriPivotGapMatrix s t z
  let X := (SchubertFreeEntry T → ℂ) × (PieriPivotGap s t → ℂ)
  let Y := {B : Matrix (Fin n) (Fin p) ℂ // B.submatrix t id = 1 ∧
    CoordinateHeadSchubertIncidence (Finset.univ.image s) B.mulVecLin.range}
  let f (u : X) : Y := by
    let B := C u.1 + M u.2
    have hNorm : B.submatrix t id = 1 := by
      change (C u.1).submatrix t id + (M u.2).submatrix t id = 1
      rw [schubertCellColumns_normalized T hT, pieriPivotGapMatrix_pivot_rows s t t.strictMono hSep, add_zero]
    refine ⟨B, hNorm, (coordinateHeadSchubertIncidence_iff_normalized_column_support s t hs hSep B hNorm).mpr ?_⟩
    intro i k hk
    change schubertCellMatrix T u.1 k (e i) + (if h : t i < k ∧ k ≤ s i then u.2 ⟨(i,k),h⟩ else 0) = 0
    rw [schubertCellMatrix_above T u.1 (e i) k ((hLe i).trans_lt hk), dite_eq_right (fun h ↦ hk.not_ge h.2), add_zero]
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,z⟩ ⟨a',z'⟩ hF
    have hM : C a + M z = C a' + M z' := congrArg Subtype.val hF
    apply Prod.ext
    · funext u
      let i := e.symm u.val.2
      let k := u.val.1
      have hBelow : k < t i := by
        change k < (e i).val
        rw [e.apply_symm_apply]
        exact u.property.2
      have hup : ¬ (t i < k ∧ k ≤ s i) := fun he ↦ (hBelow.trans he.1).false
      have h := congrFun (congrFun hM k) i
      change schubertCellMatrix T a k (e i) + (if h : t i < k ∧ k ≤ s i then z ⟨(i,k),h⟩ else 0) =
        schubertCellMatrix T a' k (e i) + (if h : t i < k ∧ k ≤ s i then z' ⟨(i,k),h⟩ else 0) at h
      rw [dite_eq_right hup, dite_eq_right hup, add_zero, add_zero, show e i = u.val.2 from e.apply_symm_apply _] at h
      exact (schubertCellMatrix_free T a u).symm.trans (h.trans (schubertCellMatrix_free T a' u))
    · funext u
      let i := u.val.1
      let k := u.val.2
      have hAbove : (e i).val < k := u.property.1
      have h := congrFun (congrFun hM k) i
      change schubertCellMatrix T a k (e i) + (if h : t i < k ∧ k ≤ s i then z ⟨(i,k),h⟩ else 0) =
        schubertCellMatrix T a' k (e i) + (if h : t i < k ∧ k ≤ s i then z' ⟨(i,k),h⟩ else 0) at h
      rwa [schubertCellMatrix_above T a (e i) k hAbove, schubertCellMatrix_above T a' (e i) k hAbove,
        dite_eq_left u.property, dite_eq_left u.property, zero_add, zero_add] at h
  · intro B
    obtain ⟨a, z, hB⟩ := exists_pieriPivotGapShear_of_normalized_incidence T hT s hs hSep B.val B.property.1 B.property.2
    refine ⟨(a,z), Subtype.ext ?_⟩
    change C a + M z = B.val
    rw [hB, pieriPivotGapShear_mul_of_normalized s t z (C a) (schubertCellColumns_normalized T hT a)]

end QtSelection.LR.Horn
