import QtSelection.LR.Horn.Spectra.PluckerTensorAdjoint

/-!
# Invariant linear form from a separating linear form

In an adjoint-closed finite-dimensional representation, a linear form
that is one along an orbit can be made invariant. Extend its restriction
from the span of the orbit by the orthogonal projection.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

/-- An adjoint-closed representation admits an invariant linear form
taking value one at a point if its orbit lies in a linear hyperplane
of the form (f=1). -/
theorem exists_invariant_linearForm_of_orbit_eq_one {G E : Type*} [Monoid G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : G →* Module.End ℂ E) (adj : G → G)
    (hAdj : ∀ g x y, ⟪x, T g y⟫_ℂ = ⟪T (adj g) x, y⟫_ℂ)
    (v : E) (f : E →ₗ[ℂ] ℂ) (hf : ∀ g, f (T g v) = 1) :
    ∃ F : E →ₗ[ℂ] ℂ, F v = 1 ∧ ∀ g x, F (T g x) = F x := by
  let W := Submodule.span ℂ (Set.range fun g ↦ T g v)
  have hV : v ∈ W := by
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have hMul (g a : G) : T g (T a v) = T (g * a) v := by rw [map_mul]; rfl
  have hW (g : G) : ∀ x ∈ W, T g x ∈ W := by
    have hLE : W ≤ W.comap (T g) := Submodule.span_le.mpr <| by
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨g * a, (hMul g a).symm⟩
    exact fun _ hx ↦ hLE hx
  have hInv (g : G) : W ≤ LinearMap.ker (f.comp (T g) - f) :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨a, rfl⟩
      change f (T g (T a v)) - f (T a v) = 0
      rw [hMul, hf (g * a), hf a, sub_self]
  let fW := f.comp W.subtype
  obtain ⟨F, hFW, hF⟩ := exists_invariant_linearForm_extension W (fun g ↦ T g) adj hAdj hW fW
    (fun g x ↦ sub_eq_zero.mp (hInv g x.property))
  refine ⟨F, (hFW ⟨v, hV⟩).trans ?_, hF⟩
  change f v = 1
  simpa using hf 1

end QtSelection.LR.Horn
