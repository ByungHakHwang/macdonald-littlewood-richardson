import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The graph of a morphism over a base is closed over a separated target
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry

universe u

/-- A relative graph into a separated target is already closed in the
relative product on its domain of definition. -/
theorem relativeGraph_isClosedImmersion {U Y S : Scheme.{u}} [Y.IsSeparated]
    (s : U ⟶ S) (t : Y ⟶ S) (g : U ⟶ Y) (h : s = g ≫ t) :
    IsClosedImmersion
      (pullback.lift (𝟙 U) g (show 𝟙 U ≫ s = g ≫ t by simpa using h)) := by
  let k := pullback.lift (𝟙 U) g (show 𝟙 U ≫ s = g ≫ t by simpa using h)
  let a := pullback.fst s t ≫ g
  let b := pullback.snd s t
  have hk : k ≫ a = k ≫ b := by
    simp only [k, a, b, pullback.lift_fst_assoc, Category.id_comp, pullback.lift_snd]
  let i := equalizer.ι a b
  let j := equalizer.lift k hk
  have hj : j ≫ i = k := equalizer.lift_ι _ _
  let q := i ≫ pullback.fst s t
  have hJq : j ≫ q = 𝟙 _ := by
    unfold q
    rw [← Category.assoc, hj, pullback.lift_fst]
  have hQj : q ≫ j = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hj, Category.id_comp]
    apply pullback.hom_ext
    · simp only [k, q, Category.assoc, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd]
      exact equalizer.condition a b
  let : IsIso j := ⟨⟨q, hJq, hQj⟩⟩
  change IsClosedImmersion k
  rw [← hj]
  infer_instance

end QtSelection.Geometry
