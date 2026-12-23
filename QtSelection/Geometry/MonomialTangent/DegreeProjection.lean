import QtSelection.Geometry.MonomialTangent.Degrees

/-!
# Homogeneous projection on the row presentation

Taking the coefficients of one bidegree commutes with the adjacent relations.
The finitely many shifts of standard cells from row generators give a direct
decomposition of the diagram Hom space.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I
local notation "H" => I →ₗ[A] Q

private def subtractCell (e : Exponent) (c : StandardCell μ) : StandardCell μ :=
  ⟨((cellExponent c.1 - e) 1, (cellExponent c.1 - e) 0), by
    apply μ.up_left_mem _ _ c.2
    · rw [Finsupp.tsub_apply, cellExponent_one]
      exact Nat.sub_le _ _
    · rw [Finsupp.tsub_apply, cellExponent_zero]
      exact Nat.sub_le _ _⟩

private theorem coefficient_smul_monomial (e : Exponent) (c : StandardCell μ) (p : Q) :
    quotientCoefficients k μ ((monomial e (1 : k)) • p) c =
      if e ≤ cellExponent c.1 then quotientCoefficients k μ p (subtractCell μ e c) else 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  change quotientCoefficients k μ
      (Ideal.Quotient.mk I (monomial e (1 : k) * p)) c = _
  rw [quotientCoefficients_mk, coeff_monomial_mul']
  split_ifs
  · rw [one_mul, quotientCoefficients_mk]
    simp only [subtractCell, cellExponent_roundTrip]
  · rfl

private def ShiftedTarget (u v : ℤ) (i : GeneratorRow μ) (e : Exponent) (c : StandardCell μ) : Prop :=
  (c.1.2 : ℤ) = (μ.rowLen i : ℤ) + u + (e 0 : ℤ) ∧
    (c.1.1 : ℤ) = (i.val : ℤ) + v + (e 1 : ℤ)

local instance (u v : ℤ) (i : GeneratorRow μ) (c : StandardCell μ) :
    Decidable (DegreeTarget μ u v i c) := by unfold DegreeTarget; infer_instance

local instance (u v : ℤ) (i : GeneratorRow μ) (e : Exponent) (c : StandardCell μ) :
    Decidable (ShiftedTarget μ u v i e c) := by unfold ShiftedTarget; infer_instance

private theorem subtractCell_target_iff (u v : ℤ) (i : GeneratorRow μ)
    (e : Exponent) (c : StandardCell μ) (h : e ≤ cellExponent c.1) :
    DegreeTarget μ u v i (subtractCell μ e c) ↔ ShiftedTarget μ u v i e c := by
  have he := tsub_add_cancel_of_le h
  have hx : (subtractCell μ e c).1.2 + e 0 = c.1.2 := by
    simpa only [Finsupp.add_apply, cellExponent_zero, subtractCell] using
      congrArg (fun d : Exponent => d 0) he
  have hy : (subtractCell μ e c).1.1 + e 1 = c.1.1 := by
    simpa only [Finsupp.add_apply, cellExponent_one, subtractCell] using
      congrArg (fun d : Exponent => d 1) he
  unfold DegreeTarget ShiftedTarget
  omega

/-- Keep only the coordinates of bidegree `(u,v)` in the value at row `i`. -/
def projectRowValue (u v : ℤ) (i : GeneratorRow μ) (p : Q) : Q :=
  (quotientCoefficients k μ).symm fun c =>
    if DegreeTarget μ u v i c then quotientCoefficients k μ p c else 0

@[simp] theorem coefficient_projectRowValue (u v : ℤ) (i : GeneratorRow μ) (p : Q)
    (c : StandardCell μ) :
    quotientCoefficients k μ (projectRowValue k μ u v i p) c =
      if DegreeTarget μ u v i c then quotientCoefficients k μ p c else 0 := by
  simp [projectRowValue]

private theorem coefficient_smul_projectRowValue (u v : ℤ) (i : GeneratorRow μ) (e : Exponent)
    (p : Q) (c : StandardCell μ) :
    quotientCoefficients k μ ((monomial e (1 : k)) • projectRowValue k μ u v i p) c =
      if ShiftedTarget μ u v i e c then quotientCoefficients k μ ((monomial e (1 : k)) • p) c else 0 := by
  by_cases he : e ≤ cellExponent c.1
  · simp only [coefficient_smul_monomial, ite_eq_left he, coefficient_projectRowValue,
      subtractCell_target_iff μ u v i e c he]
  · simp only [coefficient_smul_monomial, ite_eq_right he, ite_self]

private theorem shiftedTarget_adjacent (u v : ℤ) (i : Fin (μ.colLen 0)) (c : StandardCell μ) :
    ShiftedTarget μ u v i.castSucc (Finsupp.single 1 1) c ↔
      ShiftedTarget μ u v i.succ (Finsupp.single 0 (μ.rowLen i.castSucc - μ.rowLen i.succ)) c := by
  have hmono := μ.rowLen_anti (i : ℕ) ((i : ℕ) + 1) (Nat.le_succ i)
  have hrows : μ.rowLen ((i : ℕ) + 1) + (μ.rowLen i - μ.rowLen ((i : ℕ) + 1)) =
      μ.rowLen i := Nat.add_sub_of_le hmono
  simp [ShiftedTarget]
  omega

/-- An adjacent relation remains an equality after projection to a single shifted degree. -/
theorem projectRows_compatible (u v : ℤ) (values : GeneratorRow μ → Q)
    (h : CompatibleRows k μ values) :
    CompatibleRows k μ fun i => projectRowValue k μ u v i (values i) := by
  intro i
  dsimp only
  apply (quotientCoefficients k μ).injective
  funext c
  rw [X_pow_eq_monomial]
  change quotientCoefficients k μ
      (monomial (Finsupp.single 1 1) (1 : k) • projectRowValue k μ u v i.castSucc (values i.castSucc)) c =
    quotientCoefficients k μ
      (monomial (Finsupp.single 0 (μ.rowLen i.castSucc - μ.rowLen i.succ)) (1 : k) •
        projectRowValue k μ u v i.succ (values i.succ)) c
  rw [coefficient_smul_projectRowValue, coefficient_smul_projectRowValue]
  simp only [shiftedTarget_adjacent]
  have he := h i
  rw [X_pow_eq_monomial] at he
  rw [show (monomial (Finsupp.single 1 1) (1 : k)) = X (1 : Fin 2) from rfl, he]

/-- Projection to one bidegree as an element of the corresponding homogeneous sector. -/
def degreeProject [IsDomain k] (u v : ℤ) (φ : H) : homogeneousSector k μ u v :=
  let values : GeneratorRow μ → Q := fun i => φ (rowGenerator k μ i)
  let p : GeneratorRow μ → Q := fun i => projectRowValue k μ u v i (values i)
  let hp := projectRows_compatible k μ u v values (rowValues_compatible k μ φ)
  ⟨extendRows k μ p hp, by
    intro i c hc
    rw [extendRows_rowGenerator]
    dsimp only [p, values]
    rw [coefficient_projectRowValue, ite_eq_right hc]⟩

@[simp] theorem degreeProject_rowGenerator [IsDomain k] (u v : ℤ) (φ : H) (i : GeneratorRow μ) :
    (degreeProject k μ u v φ).1 (rowGenerator k μ i) =
      projectRowValue k μ u v i (φ (rowGenerator k μ i)) := by
  unfold degreeProject
  rw [extendRows_rowGenerator]

/-- The degree determined by a row generator and a standard target cell. -/
def rowCellDegree (i : GeneratorRow μ) (c : StandardCell μ) : ℤ × ℤ :=
  ((c.val.2 : ℤ) - (μ.rowLen i : ℤ), (c.val.1 : ℤ) - (i.val : ℤ))

theorem degreeTarget_iff_rowCellDegree (u v : ℤ) (i : GeneratorRow μ) (c : StandardCell μ) :
    DegreeTarget μ u v i c ↔ rowCellDegree μ i c = (u, v) := by
  simp only [DegreeTarget, rowCellDegree, Prod.mk.injEq]
  omega

/-- A finite set covering every degree with a possible nonzero coordinate. -/
def coordinateDegrees : Finset (ℤ × ℤ) :=
  Finset.univ.image fun p : GeneratorRow μ × StandardCell μ => rowCellDegree μ p.1 p.2

/-- The degree label of a row and target cell in the finite index set. -/
def rowCellDegreeIndex (i : GeneratorRow μ) (c : StandardCell μ) : coordinateDegrees μ :=
  ⟨rowCellDegree μ i c, Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, rfl⟩⟩

private def rowCoefficient (i : GeneratorRow μ) (c : StandardCell μ) : H →ₗ[k] k :=
  ((LinearMap.proj c).comp (quotientCoefficients k μ).toLinearMap).comp
    ((LinearMap.applyₗ (R := A) (M₂ := Q) (rowGenerator k μ i)).restrictScalars k)

/-- Sum a family of vectors in the finite family of homogeneous sectors. -/
def degreeSum :
    ((d : coordinateDegrees μ) → homogeneousSector k μ d.val.1 d.val.2) →ₗ[k] H where
  toFun f := ∑ d, (f d).1
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' s f := by simp [Finset.smul_sum]

/-- A row coefficient of the sum is taken from the uniquely matching degree. -/
theorem coefficient_degreeSum
    (f : (d : coordinateDegrees μ) → homogeneousSector k μ d.val.1 d.val.2)
    (i : GeneratorRow μ) (c : StandardCell μ) :
    quotientCoefficients k μ ((degreeSum k μ f) (rowGenerator k μ i)) c =
      quotientCoefficients k μ ((f (rowCellDegreeIndex μ i c)).1 (rowGenerator k μ i)) c := by
  change rowCoefficient k μ i c (∑ d, (f d).1) =
    rowCoefficient k μ i c ((f (rowCellDegreeIndex μ i c)).1)
  rw [map_sum]
  refine Finset.sum_eq_single (rowCellDegreeIndex μ i c) (fun d _ hd => ?_) (by simp)
  exact (f d).2 i c fun h => hd (Subtype.ext ((degreeTarget_iff_rowCellDegree μ _ _ i c).mp h).symm)

private theorem degreeSum_injective [IsDomain k] : Function.Injective (degreeSum k μ) := by
  intro f g h
  funext d
  apply Subtype.ext
  apply hom_ext_rows k μ
  intro i
  apply (quotientCoefficients k μ).injective
  funext c
  by_cases htarget : DegreeTarget μ d.val.1 d.val.2 i c
  · have hlabel : rowCellDegreeIndex μ i c = d :=
      Subtype.ext ((degreeTarget_iff_rowCellDegree μ _ _ i c).mp htarget)
    have hc := congrArg (fun p : H => quotientCoefficients k μ (p (rowGenerator k μ i)) c) h
    rw [coefficient_degreeSum, coefficient_degreeSum, hlabel] at hc
    exact hc
  · exact ((f d).2 i c htarget).trans ((g d).2 i c htarget).symm

private theorem degreeSum_surjective [IsDomain k] : Function.Surjective (degreeSum k μ) := by
  intro φ
  refine ⟨fun d => degreeProject k μ d.val.1 d.val.2 φ, ?_⟩
  apply hom_ext_rows k μ
  intro i
  apply (quotientCoefficients k μ).injective
  funext c
  have ht : DegreeTarget μ (rowCellDegreeIndex μ i c).val.1 (rowCellDegreeIndex μ i c).val.2 i c :=
    (degreeTarget_iff_rowCellDegree μ _ _ i c).mpr rfl
  rw [coefficient_degreeSum, degreeProject_rowGenerator, coefficient_projectRowValue, ite_eq_left ht]

/-- The diagram Hom space is the finite direct product of its homogeneous sectors. -/
def degreeSumEquiv [IsDomain k] :
    ((d : coordinateDegrees μ) → homogeneousSector k μ d.val.1 d.val.2) ≃ₗ[k] H :=
  LinearEquiv.ofBijective (degreeSum k μ) ⟨degreeSum_injective k μ, degreeSum_surjective k μ⟩

@[simp] theorem degreeSumEquiv_apply [IsDomain k]
    (f : (d : coordinateDegrees μ) → homogeneousSector k μ d.val.1 d.val.2) :
    degreeSumEquiv k μ f = ∑ d, (f d).1 :=
  rfl

end QtSelection.Geometry.MonomialTangent
