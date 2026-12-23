import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth loci on a fibre product

A point above two smooth points is smooth over the common base.
The smooth open of one factor pulls back to an open on which the
projection to the other factor is smooth.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.HamiltonianFlow

universe u

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [LocallyOfFinitePresentation f] {z : (pullback f g : Scheme.{u})}

/-- The pullback projection is smooth at each point over the original smooth locus. -/
theorem mem_smoothLocus_pullback_snd
    (hz : pullback.fst f g z ∈ f.smoothLocus) :
    z ∈ (pullback.snd f g).smoothLocus := by
  let U := f.smoothLocus
  have hU : Smooth (U.ι ≫ f) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext w
    exact iff_of_true w.2 (by trivial)
  let h := pullback.snd U.ι (pullback.fst f g)
  let k := pullback.fst U.ι (pullback.fst f g)
  have hPB : IsPullback k (h ≫ pullback.snd f g) (U.ι ≫ f) g :=
    (IsPullback.of_hasPullback U.ι (pullback.fst f g)).paste_vert
      (IsPullback.of_hasPullback f g)
  have hSmooth : Smooth (h ≫ pullback.snd f g) :=
    MorphismProperty.of_isPullback hPB hU
  have hOpen : IsOpenImmersion h := inferInstance
  have hz' : z ∈ Set.range h := by
    change z ∈ Set.range (pullback.snd U.ι (pullback.fst f g))
    rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
    exact hz
  obtain ⟨z', rfl⟩ := hz'
  change z' ∈ h ⁻¹ᵁ (pullback.snd f g).smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

/-- If each projection sends a point to a smooth point over the base,
then the fibre product is smooth over the base at that point. -/
theorem mem_smoothLocus_pullback_of_factors [LocallyOfFinitePresentation g]
    (hx : pullback.fst f g z ∈ f.smoothLocus)
    (hy : pullback.snd f g z ∈ g.smoothLocus) :
    z ∈ (pullback.snd f g ≫ g).smoothLocus := by
  have h := mem_smoothLocus_pullback_snd f g hx
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.stableUnderComposition _ _
    (Scheme.Hom.mem_smoothLocus.mp hy) (Scheme.Hom.mem_smoothLocus.mp h)

end QtSelection.Geometry.HamiltonianFlow
