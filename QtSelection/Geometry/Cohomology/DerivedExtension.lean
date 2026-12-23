import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Extension across a closed support in the derived category

The derived restriction triangles isolate the homological argument in
Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
Lemma 3.8.5. The input vanishing ranges and restriction isomorphism are
separate from the construction of the triangles in the geometric setting.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace QtSelection.Geometry.Cohomology

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

local notation "H" => DerivedCategory.homologyFunctor C

/-- If the two adjacent cohomology groups with support vanish, the
restriction morphism induces an isomorphism in that degree. -/
theorem isIso_homology_restriction_of_support_vanishing
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (i : ℤ)
    (h₀ : IsZero ((H i).obj T.obj₁)) (h₁ : IsZero ((H (i + 1)).obj T.obj₁)) :
    IsIso ((H i).map T.mor₂) := by
  have : Mono ((H i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i).2 (h₀.eq_of_src _ _)
  have : Epi ((H i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1)).2
      (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- A comparison extending an isomorphism on the open complement is an
isomorphism if the supports have cohomology zero below `m` and both middle
terms have cohomology zero from `m - 1` onwards. -/
theorem isIso_of_restriction_and_vanishing {T T' : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _)
    (f : T.obj₂ ⟶ T'.obj₂) (u : T.obj₃ ⟶ T'.obj₃) [IsIso u]
    (comm : f ≫ T'.mor₂ = T.mor₂ ≫ u) (m : ℤ)
    (sourceSupport : ∀ i < m, IsZero ((H i).obj T.obj₁))
    (targetSupport : ∀ i < m, IsZero ((H i).obj T'.obj₁))
    (sourceHigh : ∀ i, m - 1 ≤ i → IsZero ((H i).obj T.obj₂))
    (targetHigh : ∀ i, m - 1 ≤ i → IsZero ((H i).obj T'.obj₂)) : IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro i
  by_cases hi : i < m - 1
  · have := isIso_homology_restriction_of_support_vanishing T hT i
      (sourceSupport i (by omega)) (sourceSupport (i + 1) (by omega))
    have := isIso_homology_restriction_of_support_vanishing T' hT' i
      (targetSupport i (by omega)) (targetSupport (i + 1) (by omega))
    apply (isIso_comp_right_iff ((H i).map f) ((H i).map T'.mor₂)).1
    rw [← Functor.map_comp, comm, Functor.map_comp]
    infer_instance
  · exact (sourceHigh i (le_of_not_gt hi)).isIso (targetHigh i (le_of_not_gt hi)) _

end QtSelection.Geometry.Cohomology
