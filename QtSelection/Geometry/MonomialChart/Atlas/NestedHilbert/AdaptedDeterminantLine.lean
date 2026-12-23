import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedExactComplex
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedResidualLine
import QtSelection.Algebra.SplitComplexDeterminant

/-!
# The determinant of the adapted cotangent at a local base
-/

noncomputable section

namespace QtSelection.Geometry.NestedCommutator


open Module MonomialChart QtSelection.Algebra
open QuadraticChart (Plane)

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "Par" => linePreserving (R := R) (ι := ι)
local notation "WordVec" => Option ι → R
local notation "SmallAlgebra" => (Plane (R := R) ⧸ P.smallerPoint.toOperators.ideal)
local notation "KerMoment" => LinearMap.ker (lineMoment P.x P.y)
local notation "ImageMoment" => LinearMap.ker (canonicalLineMomentTest P)
local notation "Slice" => AdaptedDirectionSlice P

private theorem finiteProjective_rightSummand {A B C : Type*}
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module R A] [Module R B] [Module R C] [Module.Finite R A] [Module.Projective R A]
    (E : A ≃ₗ[R] B × C) : Module.Finite R C ∧ Module.Projective R C := by
  let p := (LinearMap.snd R B C).comp E.toLinearMap
  let i := E.symm.toLinearMap.comp (LinearMap.inr R B C)
  have hp : p.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (E (E.symm (0, x))).2 = x
    rw [LinearEquiv.apply_symm_apply]
  exact ⟨Module.Finite.of_surjective p (fun x ↦ ⟨i x, LinearMap.congr_fun hp x⟩),
    Module.Projective.of_split i p hp⟩

theorem adaptedSlice_finite_projective : Module.Finite R Slice ∧ Module.Projective R Slice := by
  let basisPar := linePreservingBasis (R := R) (ι := ι)
  let basisTotal := (basisPar.prod basisPar).prod (Pi.basisFun R (Option ι))
  let _ : Module.Finite R ((Par × Par) × WordVec) := Module.Finite.of_basis basisTotal
  let _ : Module.Projective R ((Par × Par) × WordVec) := Module.Projective.of_basis basisTotal
  let e := adaptedMomentSplitEquiv P
  let q : (Par × Par) →ₗ[R] KerMoment := (LinearMap.fst R KerMoment ImageMoment).comp e.toLinearMap
  let j : KerMoment →ₗ[R] (Par × Par) := e.symm.toLinearMap.comp (LinearMap.inl R KerMoment ImageMoment)
  let q' : ((Par × Par) × WordVec) →ₗ[R] FramedDirections P := q.prodMap LinearMap.id
  let j' : FramedDirections P →ₗ[R] ((Par × Par) × WordVec) := j.prodMap LinearMap.id
  have hq : q'.comp j' = LinearMap.id := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · change (e (e.symm (z.1, 0))).1 = z.1
      rw [LinearEquiv.apply_symm_apply]
    · rfl
  let _ : Module.Finite R (FramedDirections P) :=
    Module.Finite.of_surjective q' (fun z ↦ ⟨j' z, LinearMap.congr_fun hq z⟩)
  let _ : Module.Projective R (FramedDirections P) := Module.Projective.of_split j' q' hq
  exact finiteProjective_rightSummand (adaptedGaugeSplitEquiv P)

section Local

variable [IsLocalRing R]

local instance : AddCommGroup ↥KerMoment := (KerMoment).addCommGroup

local instance : AddCommGroup ↥ImageMoment := (ImageMoment).addCommGroup

local instance : AddCommGroup (FramedDirections P) := inferInstanceAs (AddCommGroup (↥KerMoment × WordVec))

local instance : AddCommGroup ↥Slice := (Slice).addCommGroup

/-- The normalized tangent of an adjacent cyclic pair over a local base
has rank twice the length of the larger module. -/
theorem adaptedSlice_finrank : Module.finrank R Slice = 2 * Fintype.card (Option ι) := by
  let _ : Module.Finite R Par := Module.Finite.of_basis (linePreservingBasis (R := R) (ι := ι))
  let _ : Module.Free R Par := Module.Free.of_basis (linePreservingBasis (R := R) (ι := ι))
  let _ : Module.Finite R SmallAlgebra := Module.Finite.of_basis P.smallerPoint.toOperators.quotientBasis
  let _ : Module.Free R SmallAlgebra := Module.Free.of_basis P.smallerPoint.toOperators.quotientBasis
  have h := splitComplex_finrank_local (R := R) (P := ↥Par) (K := ↥KerMoment) (I := ↥ImageMoment) (V := WordVec) (W := SmallAlgebra) (H := ↥Slice)
    (adaptedMomentSplitEquiv P) (adaptedTestSplitEquiv P)
    (adaptedGaugeSplitEquiv P)
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis P.smallerPoint.toOperators.quotientBasis] at h
  rw [Fintype.card_option] at h ⊢
  omega

open scoped TensorProduct

end Local

end QtSelection.Geometry.NestedCommutator
