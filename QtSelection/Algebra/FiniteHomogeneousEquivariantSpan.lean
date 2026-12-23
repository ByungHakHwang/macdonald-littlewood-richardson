import QtSelection.Algebra.FiniteEquivariantSpan
import QtSelection.Algebra.FiniteGradedFreeResolution
import QtSelection.Algebra.GradedModuleTruncation
import QtSelection.Algebra.HomogeneousSpan

/-!
# Bounded-below finite graded modules from equivariant homogeneous spans
-/

noncomputable section

open DirectSum

namespace QtSelection.Algebra

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "W" => finiteEquivariantSpan ρ v
set_option hygiene true

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
  {M : Type u} [AddCommGroup M] [Module S M] [Module.Finite R A]
  (ringGrade : ℕ → AddSubmonoid S) [GradedRing ringGrade]
  (moduleGrade : ℕ → AddSubmonoid M) [Decomposition moduleGrade]
  [SetLike.GradedSMul ringGrade moduleGrade]
  (ρ : A →+* Module.End S M) {ι : Type*} [Finite ι] (v : ι → M) (degree : ι → ℕ)

include ringGrade in
omit [Finite ι] in
private theorem equivariantSpan_isHomogeneous
    (hGrade : ∀ (a : A) d x, x ∈ moduleGrade d → ρ a x ∈ moduleGrade d)
    (hv : ∀ i, v i ∈ moduleGrade (degree i)) :
    SetLike.IsHomogeneous moduleGrade W := by
  apply span_isHomogeneous_of_generators ringGrade
  rintro _ ⟨⟨a, i⟩, rfl⟩
  exact ⟨degree i, hGrade a _ _ (hv i)⟩

omit [Finite ι] in
private theorem equivariantSpan_le_truncation
    (hGrade : ∀ (a : A) d x, x ∈ moduleGrade d → ρ a x ∈ moduleGrade d)
    (hv : ∀ i, v i ∈ moduleGrade (degree i)) (D : ℕ) (hD : ∀ i, D ≤ degree i) :
    W ≤ gradedModuleTruncation ringGrade moduleGrade D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, i⟩, rfl⟩
  exact mem_gradedModuleTruncation_of_degree_le ringGrade moduleGrade D (hD i)
    (hGrade a _ _ (hv i))

/-- Inside a graded module, a choice of finitely many homogeneous
generators gives an actual bounded-below finite graded model stable
under any finite algebra acting compatibly and preserving degrees. -/
def finiteHomogeneousEquivariantSpan
    (hρ : ∀ (r : R) (x : M), ρ (algebraMap R A r) x = algebraMap R S r • x)
    (hGrade : ∀ (a : A) d x, x ∈ moduleGrade d → ρ a x ∈ moduleGrade d)
    (hv : ∀ i, v i ∈ moduleGrade (degree i)) (D : ℕ) (hD : ∀ i, D ≤ degree i) :
    FiniteGradedModule ringGrade D where
  obj := ModuleCat.of S W
  grade := gradedSubmoduleGrade moduleGrade W
  decomposition := gradedSubmoduleDecomposition moduleGrade W
    (equivariantSpan_isHomogeneous ringGrade moduleGrade ρ v degree hGrade hv)
  gradedSMul := gradedSubmoduleGrade_gradedSMul moduleGrade W ringGrade
  finite := Module.Finite.of_fg (finiteEquivariantSpan_fg ρ v hρ)
  eq_zero_of_degree_lt := by
    intro d hd x hx
    have h := DirectSum.decompose_of_mem_same moduleGrade (show (x : M) ∈ moduleGrade d from hx)
    have hz := (equivariantSpan_le_truncation ringGrade moduleGrade ρ v degree hGrade hv D hD
      x.property) d hd
    rw [hz] at h
    exact Subtype.ext h.symm

omit [Module.Finite R A] [Finite ι] in
/-- Each element of the coefficient algebra acts as a linear
endomorphism of the finite stable span. -/
def finiteEquivariantSpanAction : A →+* Module.End S W where
  toFun a :=
    { toFun := fun x ↦ ⟨ρ a x, finiteEquivariantSpan_stable ρ v a x.property⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' _ _ := Subtype.ext (LinearMap.map_smul _ _ _) }
  map_zero' := by ext x; exact congrArg (fun f : Module.End S M ↦ f x) (map_zero ρ)
  map_one' := by ext x; exact congrArg (fun f : Module.End S M ↦ f x) (map_one ρ)
  map_add' a b := by ext x; exact congrArg (fun f : Module.End S M ↦ f x) (map_add ρ a b)
  map_mul' a b := by ext x; exact congrArg (fun f : Module.End S M ↦ f x) (map_mul ρ a b)

end QtSelection.Algebra
