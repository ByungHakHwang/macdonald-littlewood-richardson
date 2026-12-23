import QtSelection.Geometry.Punctual.GenericDimension

/-!
# Parameter bounds for integral morphisms at generic points
-/

namespace QtSelection.Geometry.Punctual

open Algebra

universe u

/-- For an affine domain integral over its ambient coefficient algebra,
the dimension is bounded by the transcendence degree of any subfield
containing the ambient coefficient image in an extension field. -/
theorem ringKrullDim_le_of_integral_ambient_range {K R Q L : Type u}
    [Field K] [CommRing R] [CommRing Q] [IsDomain Q] [Field L]
    [Algebra K R] [Algebra K Q] [Algebra K L] [Algebra.FiniteType K Q]
    (f : R →ₐ[K] Q) (hIntegral : f.IsIntegral) (g : Q →ₐ[K] L) (hInjective : Function.Injective g)
    (E : IntermediateField K L) (hE : ∀ r, g (f r) ∈ E) {d : ℕ}
    (hd : Algebra.trdeg K E ≤ d) : ringKrullDim Q ≤ d := by
  let fE : R →ₐ[K] E := (g.comp f).codRestrict E.toSubalgebra hE
  have hMap : (algebraMap E L).comp fE.toRingHom = g.toRingHom.comp f.toRingHom := rfl
  have hInt (q : Q) : IsIntegral E (g q) := by
    have hq := (hIntegral q).map g.toRingHom
    rw [← hMap] at hq
    exact hq.of_comp
  let F := IntermediateField.adjoin E (Set.range g)
  let hAlgebraic : Algebra.IsAlgebraic E F := IntermediateField.isAlgebraic_adjoin
    (by rintro x ⟨q, rfl⟩; exact hInt q)
  have hF : Algebra.trdeg K F = Algebra.trdeg K E := by
    simpa only [trdeg_eq_zero, add_zero] using (trdeg_add_eq K E (A := F)).symm
  let gF : Q →ₐ[K] F := g.codRestrict (F.restrictScalars K).toSubalgebra
    (fun q ↦ IntermediateField.subset_adjoin E (Set.range g) ⟨q, rfl⟩)
  have hgF : Function.Injective gF := fun _ _ h ↦ hInjective (congrArg Subtype.val h)
  apply (ringKrullDim_le_iff_trdeg_le_nat K Q d).mpr
  rw [← hF] at hd
  exact (trdeg_le_of_injective gF hgF).trans hd

end QtSelection.Geometry.Punctual
