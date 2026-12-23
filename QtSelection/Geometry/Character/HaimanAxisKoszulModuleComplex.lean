import QtSelection.Geometry.Character.HaimanAxisKoszulComplex
import QtSelection.Geometry.Character.KoszulScalarResolution
import QtSelection.Geometry.Character.LinearChainModuleHomology

/-!
# The one-axis Koszul complex in the category of modules

The chain complex on the actual monomial fibre is the scalar restriction
of the Koszul complex on the fibre coordinates. Its component comparison
is the same base change of subset bases used in the linear differential.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

variable (K : Type) [Field K] (μ : YoungDiagram)

private abbrev labels (n : ℕ) : Type := OrderedLabel.{0} n

local notation "L" => labels μ.card
local notation "F" => monomialIsospectralFiberRing K μ

/-- The chosen coordinate of each labelled point on the monomial fibre. -/
abbrev monomialAxisKoszulEquations (axis : Bool) : Fin μ.card → F :=
  fun i ↦ monomialIsospectralFiberCoordinate K μ (ULift.up i, axis)

private def axisGradeScalarEquiv (axis : Bool) (r : ℕ) :
    Koszul.grade F L r ≃ₗ[K] (Koszul.scalarComplex K (monomialAxisKoszulEquations K μ axis)).X r where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c z := by
    change (c • z : Koszul.grade F L r) = (algebraMap K F c) • z
    apply Subtype.ext
    ext i
    change (c • z.val) i = ((algebraMap K F c) • z.val) i
    rw [Finsupp.smul_apply, Finsupp.smul_apply]
    change c • z.val i = (algebraMap K F c) * z.val i
    exact Algebra.smul_def c (z.val i)

/-- In each degree, base change the Koszul subset basis to the fibre ring. -/
def monomialAxisKoszulModuleTermEquiv (axis : Bool) (r : ℕ) :
    monomialAxisKoszulTerm K μ r ≃ₗ[K] (Koszul.scalarComplex K (monomialAxisKoszulEquations K μ axis)).X r :=
  ((Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F r).restrictScalars K).trans
    (axisGradeScalarEquiv K μ axis r)

@[simp]
theorem monomialAxisKoszulModuleTermEquiv_tmul (axis : Bool) (r : ℕ) (x : F) (z : Koszul.grade K L r) :
    (monomialAxisKoszulModuleTermEquiv K μ axis r (x ⊗ₜ[K] z) : Koszul.grade F L r) =
      x • Koszul.gradeCoefficientMap F r z := by
  change Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F r (x ⊗ₜ[K] z) = _
  have h : x ⊗ₜ[K] z = x • ((1 : F) ⊗ₜ[K] z) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, Koszul.gradeBaseChangeEquiv_tmul_one]

set_option maxRecDepth 3000 in
/-- The actual linear one-axis complex is the Koszul complex on the fibre
coordinates, with scalars restricted to the field. -/
def monomialAxisKoszulModuleComplexIso (axis : Bool) :
    (monomialAxisKoszulComplex K μ axis).toChainComplex ≅
      Koszul.scalarComplex K (monomialAxisKoszulEquations K μ axis) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun r ↦ (monomialAxisKoszulModuleTermEquiv K μ axis r).toModuleIso) ?_
  intro i j hij
  have h : j + 1 = i := hij
  subst i
  rw [LinearChain.toChainComplex_d_succ, Koszul.scalarComplex_d_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let e (r : ℕ) := (Koszul.gradeBaseChangeEquiv (R := K) (ι := L) F r).restrictScalars K
  change Koszul.gradeBoundary (Koszul.finEquations (monomialAxisKoszulEquations K μ axis)) j (e (j + 1) z) =
    e j ((monomialAxisKoszulComplex K μ axis).differential j z)
  have hd : (monomialAxisKoszulComplex K μ axis).differential j z =
      (e j).symm (Koszul.gradeBoundary (Koszul.finEquations (monomialAxisKoszulEquations K μ axis)) j
        (e (j + 1) z)) := rfl
  rw [hd, LinearEquiv.apply_symm_apply]

@[simp]
theorem monomialAxisKoszulModuleComplexIso_hom_f (axis : Bool) (p : ℕ) :
    ((monomialAxisKoszulModuleComplexIso K μ axis).hom.f p).hom =
      (monomialAxisKoszulModuleTermEquiv K μ axis p).toLinearMap := rfl

end QtSelection.Geometry.Character
