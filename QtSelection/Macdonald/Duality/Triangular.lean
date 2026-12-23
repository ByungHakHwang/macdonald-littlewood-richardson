module

public import QtSelection.Macdonald.OrthogonalTriangular
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Triangularity of the dual Macdonald family

A unitriangular family in the monomial basis has a dual family that is
unitriangular in the opposite direction in the generating basis.
-/

@[expose] public section

namespace QtSelection.Macdonald

variable {ι K V : Type*} [PartialOrder ι] [WellFoundedLT ι] [DecidableEq ι]
  [Field K] [AddCommGroup V] [Module K V]

omit [PartialOrder ι] [WellFoundedLT ι] in
private theorem dual_coordinate_eq_pairing
    (B : LinearMap.BilinForm K V) (m g : Module.Basis ι K V)
    (hpair : ∀ i j, B (g i) (m j) = if i = j then 1 else 0) (x : V) (j : ι) :
    g.repr x j = B x (m j) := by
  have h : g.coord j = B.flip (m j) := by
    apply g.ext
    intro i
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hpair]
  exact congrArg (fun L : V →ₗ[K] K ↦ L x) h

private theorem dual_coord_of_not_lt
    (B : LinearMap.BilinForm K V) (m g : Module.Basis ι K V) (p Q : ι → V)
    (hmg : ∀ i j, B (g i) (m j) = if i = j then 1 else 0)
    (hpQ : ∀ i j, B (Q i) (p j) = if i = j then 1 else 0)
    (hp : ∀ i, p i - m i ∈ Submodule.span K (m '' Set.Iio i))
    (i j : ι) (hij : ¬ i < j) :
    g.repr (Q i) j = if i = j then 1 else 0 := by
  have hspan : p j - m j ∈ Submodule.span K (p '' Set.Iio j) :=
    QtSelection.span_Iio_le_of_triangular m p hp j (hp j)
  have hker : Submodule.span K (p '' Set.Iio j) ≤ LinearMap.ker (B (Q i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change B (Q i) (p k) = 0
    have hne : i ≠ k := fun h ↦ hij (h ▸ hk)
    rw [hpQ, ite_eq_right hne]
  have hz : B (Q i) (p j - m j) = 0 := hker hspan
  rw [map_sub, sub_eq_zero] at hz
  rw [dual_coordinate_eq_pairing B m g hmg, ← hz, hpQ]

/-- The family dual to a lower-unitriangular family is upper-unitriangular
in the basis dual to the original reference basis. -/
theorem dual_sub_mem_span_upper
    (B : LinearMap.BilinForm K V) (m g : Module.Basis ι K V) (p Q : ι → V)
    (hmg : ∀ i j, B (g i) (m j) = if i = j then 1 else 0)
    (hpQ : ∀ i j, B (Q i) (p j) = if i = j then 1 else 0)
    (hp : ∀ i, p i - m i ∈ Submodule.span K (m '' Set.Iio i)) (i : ι) :
    Q i - g i ∈ Submodule.span K (g '' Set.Ioi i) := by
  apply g.mem_span_image.mpr
  intro j hj
  change i < j
  by_contra h
  have hcoord := dual_coord_of_not_lt B m g p Q hmg hpQ hp i j h
  apply Finsupp.mem_support_iff.mp hj
  simp only [map_sub, Finsupp.sub_apply, Module.Basis.repr_self, Finsupp.single_apply,
    hcoord, sub_self]

end QtSelection.Macdonald
