import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.MatchingAlgebra

/-!
# The vanishing of ordered matching relations
-/

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

variable {K P A B : Type u} [CommRing K] [CommRing P] [CommRing A] [CommRing B]
variable [Algebra K P] [Algebra K A] [Algebra K B]

/-- For a surjective presentation of the ordered output, the extended
matching relations vanish exactly when its generators descend uniquely to
the input algebra. -/
theorem orderedRelationMap_eq_bot_iff_existsUnique_descent
    (a : P →ₐ[K] A) (b : P →ₐ[K] B) (hb : Function.Surjective b) :
    (RingHom.ker b.toRingHom).map a.toRingHom = ⊥ ↔
      ∃! f : B →ₐ[K] A, f.comp b = a := by
  rw [Ideal.map_eq_bot_iff_le_ker]
  constructor
  · intro hk
    let f := AlgHom.liftOfSurjective b hb a hk
    have hf : f.comp b = a := AlgHom.liftOfSurjective_comp b hb a hk
    refine ⟨f, hf, fun g hg ↦ ?_⟩
    ext x
    obtain ⟨y, rfl⟩ := hb x
    exact DFunLike.congr_fun (hg.trans hf.symm) y
  · rintro ⟨f, hf, _⟩ x hx
    change b x = 0 at hx
    change a x = 0
    rw [← hf, AlgHom.comp_apply, hx, map_zero]

end QtSelection.Geometry.MonomialChart.Atlas
