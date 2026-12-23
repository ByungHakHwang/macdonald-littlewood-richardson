import QtSelection.Geometry.Polygraph.ArrangementHorizontalCoefficients

/-!
# Vertical-linear homogeneous modules of a polygraph
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "F" => FractionRing V
attribute [local instance] horizontalPolynomialVerticalAlgebra

/-- The horizontal projection is linear over all vertical coefficients. -/
def horizontalDegreeProjection (d : ℕ) : A →ₗ[V] A where
  toFun := horizontalComponent K ι κ d
  map_add' := map_add (horizontalComponent K ι κ d)
  map_smul' c a := by
    apply evalHorizontalSections_injective K ι κ
    funext f
    rw [RingHom.id_apply]
    change evalHorizontalSections K ι κ (horizontalComponent K ι κ d (c • a)) f =
      evalHorizontalSections K ι κ (c • horizontalComponent K ι κ d a) f
    simp only [evalHorizontalSections_component, Algebra.smul_def, map_mul, AlgHom.commutes,
      Pi.mul_apply]
    change homogeneousComponent d
      (C (algebraMap V F c) * evalHorizontalSections K ι κ a f) =
      C (algebraMap V F c) * homogeneousComponent d (evalHorizontalSections K ι κ a f)
    exact homogeneousComponent_C_mul _ _ _

@[simp]
theorem horizontalDegreeProjection_apply (d : ℕ) (a : A) :
    horizontalDegreeProjection K ι κ d a = horizontalComponent K ι κ d a :=
  rfl

/-- The horizontal pieces are pairwise orthogonal idempotents. -/
theorem horizontalDegreeProjection_projection (d e : ℕ) (a : A) :
    horizontalDegreeProjection K ι κ d (horizontalDegreeProjection K ι κ e a) =
      if d = e then horizontalDegreeProjection K ι κ e a else 0 := by
  apply evalHorizontalSections_injective K ι κ
  funext f
  simp only [horizontalDegreeProjection_apply]
  by_cases h : d = e
  · subst d
    rw [ite_eq_left rfl, evalHorizontalSections_component, evalHorizontalSections_component]
    exact homogeneousComponent_eq_self
      (homogeneousComponent_isHomogeneous e (evalHorizontalSections K ι κ a f))
  · rw [ite_eq_right h, evalHorizontalSections_component, evalHorizontalSections_component]
    rw [map_zero, Pi.zero_apply]
    exact (homogeneousComponent_isHomogeneous e
      (evalHorizontalSections K ι κ a f)).weightedHomogeneousComponent_ne d h

/-- Functions of one horizontal degree, regarded as a module over all vertical variables. -/
def horizontalDegreeModule (d : ℕ) : Submodule V A :=
  (horizontalDegreeProjection K ι κ d - LinearMap.id).ker

theorem mem_horizontalDegreeModule (d : ℕ) (a : A) :
    a ∈ horizontalDegreeModule K ι κ d ↔ horizontalDegreeProjection K ι κ d a = a := by
  change horizontalDegreeProjection K ι κ d a - a = 0 ↔ _
  exact sub_eq_zero

theorem horizontalDegreeProjection_mem (d : ℕ) (a : A) :
    horizontalDegreeProjection K ι κ d a ∈ horizontalDegreeModule K ι κ d := by
  rw [mem_horizontalDegreeModule, horizontalDegreeProjection_projection, ite_eq_left rfl]

/-- Every arranged ideal is closed under all horizontal degree projections. -/
theorem horizontalDegreeProjection_mem_arrangementIdeal [DecidableEq ι]
    (m : ℕ) (original : Finset ι) (added : Finset κ) (d : ℕ) {a : A}
    (ha : a ∈ arrangementIdeal K ι κ m original added) :
    horizontalDegreeProjection K ι κ d a ∈ arrangementIdeal K ι κ m original added := by
  rw [mem_arrangementIdeal_iff_horizontalCoeffs] at ha ⊢
  intro f e he
  rw [horizontalDegreeProjection_apply, evalHorizontalSections_component, coeff_homogeneousComponent,
    ha f e he, ite_self]

end QtSelection.Geometry.Polygraph
