import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ScaleGrading

/-!
# The ordered coordinate grading on a quotient
-/

noncomputable section

open scoped DirectSum

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial

universe u

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A] {n : ℕ}

local notation "P" => OrderedCoordinateRing K n
local notation "w" => (orderedVariableBidegree (n := n))
local notation "Source" => weightedHomogeneousSubmodule K w

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The degree-`m` subspace in the quotient is the image of the degree-`m`
subspace of ordered coordinate polynomials. -/
def orderedQuotientHomogeneousSubmodule (f : P →ₐ[K] A) (m : ℕ × ℕ) : Submodule K A :=
  (Source m).map f.toLinearMap

variable (f : OrderedCoordinateRing K n →ₐ[K] A)

local notation "Target" => orderedQuotientHomogeneousSubmodule f

private def mapHomogeneousPiece (m : ℕ × ℕ) : Source m →ₗ[K] Target m :=
  (f.toLinearMap.comp (Source m).subtype).codRestrict (Target m) fun p ↦ ⟨p, p.property, rfl⟩

private theorem mapHomogeneousPiece_surjective (m : ℕ × ℕ) :
    Function.Surjective (mapHomogeneousPiece f m) := by
  rintro ⟨a, p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

private def mapHomogeneousDecomposition : P →ₗ[K] ⨁ m, Target m :=
  (DirectSum.lmap (mapHomogeneousPiece f)).comp (DirectSum.decomposeLinearEquiv Source).toLinearMap

private theorem mapHomogeneousDecomposition_apply (p : P) (m : ℕ × ℕ) :
    ((mapHomogeneousDecomposition f p m : Target m) : A) = f (weightedHomogeneousComponent w m p) := by
  change f (((weightedDecomposition K w).decompose' p m : Source m) : P) = _
  rw [weightedDecomposition.decompose'_apply]

private theorem kernel_mapHomogeneousDecomposition (hKer : (RingHom.ker f.toRingHom).IsHomogeneous Source) :
    f.toLinearMap.ker ≤ (mapHomogeneousDecomposition f).ker := by
  intro p hp
  apply LinearMap.mem_ker.mpr
  apply DFinsupp.ext
  intro m
  apply Subtype.ext
  rw [mapHomogeneousDecomposition_apply]
  exact weightedHomogeneousComponent_mem_of_mem K w hKer (show p ∈ RingHom.ker f.toRingHom from hp) m

private def liftHomogeneousDecomposition (hf : Function.Surjective f)
    (hKer : (RingHom.ker f.toRingHom).IsHomogeneous Source) : A →ₗ[K] ⨁ m, Target m := by
  let g : P →ₗ[K] ⨁ m, Target m := mapHomogeneousDecomposition f
  have hg : LinearMap.ker f.toLinearMap ≤ LinearMap.ker g := kernel_mapHomogeneousDecomposition f hKer
  have hl : Function.Surjective f.toLinearMap := hf
  exact LinearMap.liftOfSurjective (f := f.toLinearMap) (M₃ := ⨁ m, Target m) hl ⟨g, hg⟩

private theorem liftHomogeneousDecomposition_apply (hf : Function.Surjective f)
    (hKer : (RingHom.ker f.toRingHom).IsHomogeneous Source) (p : P) :
    liftHomogeneousDecomposition f hf hKer (f p) = mapHomogeneousDecomposition f p :=
  LinearMap.equivOfSurjective_apply (f := f.toLinearMap) hf _

private theorem coeLinearMap_mapHomogeneousDecomposition (p : P) :
    DirectSum.coeLinearMap Target (mapHomogeneousDecomposition f p) = f p := by
  have h : (DirectSum.coeLinearMap Target).comp (DirectSum.lmap (mapHomogeneousPiece f)) =
      f.toLinearMap.comp (DirectSum.coeLinearMap Source) := by
    apply DirectSum.linearMap_ext
    intro m
    ext a
    simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
    rfl
  change ((DirectSum.coeLinearMap Target).comp (DirectSum.lmap (mapHomogeneousPiece f)))
      (DirectSum.decomposeLinearEquiv Source p) = _
  rw [h, LinearMap.comp_apply]
  change f ((DirectSum.decomposeLinearEquiv Source).symm (DirectSum.decomposeLinearEquiv Source p)) = f p
  rw [LinearEquiv.symm_apply_apply]

@[instance_reducible]
private def orderedQuotientDecomposition (hf : Function.Surjective f)
    (hKer : (RingHom.ker f.toRingHom).IsHomogeneous Source) : DirectSum.Decomposition Target :=
  DirectSum.Decomposition.ofLinearMap Target (liftHomogeneousDecomposition f hf hKer)
    (by
      ext a
      obtain ⟨p, rfl⟩ := hf a
      rw [LinearMap.comp_apply, liftHomogeneousDecomposition_apply, coeLinearMap_mapHomogeneousDecomposition,
        LinearMap.id_apply])
    (by
      apply DirectSum.linearMap_ext
      intro m
      apply LinearMap.ext
      intro a
      obtain ⟨p, rfl⟩ := mapHomogeneousPiece_surjective f m a
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change liftHomogeneousDecomposition f hf hKer (f (p : P)) =
        DirectSum.of (fun j ↦ ↥(Target j)) m (mapHomogeneousPiece f m p)
      rw [liftHomogeneousDecomposition_apply]
      change DirectSum.lmap (mapHomogeneousPiece f) (DirectSum.decompose Source (p : P)) = _
      rw [DirectSum.decompose_coe, DirectSum.lmap_of])

/-- A surjective evaluation with bihomogeneous kernel realizes its target as
a bidegree-graded algebra. -/
@[instance_reducible]
def orderedQuotientGradedAlgebra (hf : Function.Surjective f)
    (hKer : (RingHom.ker f.toRingHom).IsHomogeneous Source) : GradedAlgebra Target where
  toDecomposition := orderedQuotientDecomposition f hf hKer
  one_mem := ⟨1, SetLike.one_mem_graded Source, map_one f⟩
  mul_mem := by
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, SetLike.mul_mem_graded hp hq, map_mul f p q⟩

end QtSelection.Geometry.MonomialChart.Atlas
