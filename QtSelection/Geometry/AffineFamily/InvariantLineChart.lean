import QtSelection.Geometry.AffineFamily.ProjectiveLineChart
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Polynomial equations for invariant lines on an affine projective chart
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.AffineFamily

variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  (U : σ → ι → ι → R) (j : ι)

local notation "Coord" => MvPolynomial {i : ι // i ≠ j} R

/-- Homogeneous coordinates with the distinguished coordinate set to one. -/
def invariantLineChartCoordinate (i : ι) : Coord :=
  if h : i = j then 1 else X ⟨i, h⟩

/-- The minor comparing the given row with the distinguished row. -/
def invariantLineChartEquation (s : σ) (i : ι) : Coord :=
  (∑ k, C (U s i k) * invariantLineChartCoordinate (R := R) j k) -
    (∑ k, C (U s j k) * invariantLineChartCoordinate (R := R) j k) *
      invariantLineChartCoordinate (R := R) j i

/-- The closed invariant-line subscheme of a standard affine chart. -/
abbrev InvariantLineChartRing :=
  Coord ⧸ Ideal.span (Set.range fun p : σ × ι ↦ invariantLineChartEquation U j p.1 p.2)

variable (T : Type*) [CommRing T] [Algebra R T]

/-- The normalized coordinate solutions over a test algebra. Each operator
has eigenvalue given by the distinguished coordinate of its action. -/
abbrev InvariantLineChartSolution :=
  {v : ι → T // v j = 1 ∧ ∀ s : σ, ∀ i : ι,
    (∑ k, algebraMap R T (U s i k) * v k) =
      (∑ k, algebraMap R T (U s j k) * v k) * v i}

omit [Fintype ι] in
private theorem aeval_invariantLineChartCoordinate (v : ι → T) (hv : v j = 1) (i : ι) :
    aeval (fun k : {k : ι // k ≠ j} ↦ v k.val)
      (invariantLineChartCoordinate (R := R) j i) = v i := by
  by_cases h : i = j
  · subst i
    simp [invariantLineChartCoordinate, hv]
  · simp [invariantLineChartCoordinate, h]

private theorem aeval_invariantLineChartEquation_eq_zero (v : ι → T) (hv : v j = 1)
    (s : σ) (i : ι) :
    aeval (fun k : {k : ι // k ≠ j} ↦ v k.val) (invariantLineChartEquation U j s i) = 0 ↔
      (∑ k, algebraMap R T (U s i k) * v k) =
        (∑ k, algebraMap R T (U s j k) * v k) * v i := by
  simp only [invariantLineChartEquation, map_sub, map_sum, map_mul, aeval_C,
    aeval_invariantLineChartCoordinate j T v hv, sub_eq_zero]

private def evalInvariantLineChartSolution (v : InvariantLineChartSolution U j T) :
    InvariantLineChartRing U j →ₐ[R] T := by
  let f : Coord →ₐ[R] T := aeval (fun k : {k : ι // k ≠ j} ↦ v.val k.val)
  refine Ideal.Quotient.liftₐ _ f ?_
  have h : Ideal.span (Set.range fun p : σ × ι ↦ invariantLineChartEquation U j p.1 p.2) ≤
      RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨s, i⟩, rfl⟩
    exact (aeval_invariantLineChartEquation_eq_zero U j T v.val v.property.1 s i).mpr (v.property.2 s i)
  exact fun _ ha ↦ h ha

private def invariantLineChartPointVector (f : InvariantLineChartRing U j →ₐ[R] T) (i : ι) : T :=
  f (Ideal.Quotient.mk _ (invariantLineChartCoordinate (R := R) j i))

private theorem invariantLineChartPointVector_distinguished (f : InvariantLineChartRing U j →ₐ[R] T) :
    invariantLineChartPointVector U j T f j = 1 := by
  simp [invariantLineChartPointVector, invariantLineChartCoordinate]

private theorem invariantLineChartPointVector_aeval (f : InvariantLineChartRing U j →ₐ[R] T) :
    aeval (fun k : {k : ι // k ≠ j} ↦ invariantLineChartPointVector U j T f k.val) =
      f.comp (Ideal.Quotient.mkₐ R (Ideal.span (Set.range fun p : σ × ι ↦ invariantLineChartEquation U j p.1 p.2))) := by
  apply algHom_ext
  intro k
  rw [aeval_X]
  simp only [invariantLineChartPointVector, invariantLineChartCoordinate, dite_eq_right k.property,
    AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- Points of the explicit affine scheme are exactly normalized simultaneous
invariant vectors. -/
def invariantLineChartPointEquiv :
    InvariantLineChartSolution U j T ≃ (InvariantLineChartRing U j →ₐ[R] T) where
  toFun := evalInvariantLineChartSolution U j T
  invFun f := ⟨invariantLineChartPointVector U j T f, invariantLineChartPointVector_distinguished U j T f,
    fun s i ↦ (aeval_invariantLineChartEquation_eq_zero U j T _
      (invariantLineChartPointVector_distinguished U j T f) s i).mp (by
        rw [invariantLineChartPointVector_aeval]
        change f (Ideal.Quotient.mk _ (invariantLineChartEquation U j s i)) = 0
        have hE : invariantLineChartEquation U j s i ∈
            Ideal.span (Set.range fun p : σ × ι ↦ invariantLineChartEquation U j p.1 p.2) :=
          Ideal.subset_span (Set.mem_range.mpr ⟨(s, i), rfl⟩)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hE, map_zero])⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    exact aeval_invariantLineChartCoordinate j T v.val v.property.1 i
  right_inv f := by
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change aeval (fun k : {k : ι // k ≠ j} ↦ invariantLineChartPointVector U j T f k.val) p = _
    rw [invariantLineChartPointVector_aeval]
    rfl

/-- The universal projective coordinates of an invariant line are read by
ordinary evaluation in the quotient chart ring. -/
@[simp]
theorem invariantLineChartPointEquiv_symm_coordinate
    (f : InvariantLineChartRing U j →ₐ[R] T) (i : ι) :
    ((invariantLineChartPointEquiv U j T).symm f).val i =
      f (Ideal.Quotient.mk _ (invariantLineChartCoordinate (R := R) j i)) := rfl

end QtSelection.Geometry.AffineFamily
