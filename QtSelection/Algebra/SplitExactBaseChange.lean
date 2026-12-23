import Mathlib.RingTheory.Flat.IsBaseChange

/-!
# Base change of a split exact sequence
-/

namespace IsBaseChange

open LinearMap

variable {R S M N Q M' N' Q' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
  [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
  [AddCommGroup Q'] [Module R Q'] [Module S Q'] [IsScalarTower R S Q']

private theorem splitExact_baseChange
    {f : M →ₗ[R] N} {g : N →ₗ[R] Q}
    (hex : Function.Exact f g) (hinj : Function.Injective f)
    (s : Q →ₗ[R] N) (hs : g.comp s = LinearMap.id) :
    Function.Exact (f.baseChange S) (g.baseChange S) ∧ Function.Injective (f.baseChange S) := by
  let split := hex.splitSurjectiveEquiv hinj ⟨s, hs⟩
  let E := split.val
  let r := (LinearMap.fst R M Q).comp E.toLinearMap
  let t := E.symm.toLinearMap.comp (LinearMap.inr R M Q)
  have hf (x : M) : f x = E.symm (x, 0) := LinearMap.congr_fun split.property.1 x
  have hg (x : N) : g x = (E x).2 := LinearMap.congr_fun split.property.2 x
  have hrf : r.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (E (f x)).1 = x
    rw [hf, LinearEquiv.apply_symm_apply]
  have hsum : f.comp r + t.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change f (E x).1 + E.symm (0, g x) = x
    rw [hf, hg, ← map_add]
    simp
  have hrfS : (r.baseChange S).comp (f.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hrf, LinearMap.baseChange_id]
  have hsumS : (f.baseChange S).comp (r.baseChange S) +
      (t.baseChange S).comp (g.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
      hsum, LinearMap.baseChange_id]
  have hgfS : (g.baseChange S).comp (f.baseChange S) = 0 := by
    rw [← LinearMap.baseChange_comp, hex.linearMap_comp_eq_zero, LinearMap.baseChange_zero]
  constructor
  · intro x
    constructor
    · intro hz
      refine ⟨r.baseChange S x, ?_⟩
      have h := LinearMap.congr_fun hsumS x
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, add_zero,
        LinearMap.id_apply] using h
    · rintro ⟨z, rfl⟩
      exact LinearMap.congr_fun hgfS z
  · exact Function.LeftInverse.injective (LinearMap.congr_fun hrfS)

/-- In a diagram of short exact sequences with split top row, if the middle
and right maps present extensions of scalars, so does the left map. -/
theorem of_split_left_exact
    (u : M →ₗ[R] M') (v : N →ₗ[R] N') (w : Q →ₗ[R] Q')
    {f : M →ₗ[R] N} {g : N →ₗ[R] Q} {f' : M' →ₗ[S] N'} {g' : N' →ₗ[S] Q'}
    (h₁ : v.comp f = (f'.restrictScalars R).comp u)
    (h₂ : w.comp g = (g'.restrictScalars R).comp v)
    (hv : IsBaseChange S v) (hw : IsBaseChange S w)
    (hex : Function.Exact f g) (hf : Function.Injective f)
    (s : Q →ₗ[R] N) (hs : g.comp s = LinearMap.id)
    (hex' : Function.Exact f' g') (hf' : Function.Injective f') : IsBaseChange S u := by
  have hS := splitExact_baseChange (S := S) hex hf s hs
  simp only [IsBaseChange, IsTensorProduct] at hv hw ⊢
  refine LinearMap.bijective_of_bijective_of_injective_of_left_exact
    ((f.baseChange S).restrictScalars R) ((g.baseChange S).restrictScalars R)
    (f'.restrictScalars R) (g'.restrictScalars R) _ _ _ ?_ ?_ hS.1 hex' hv hw.1 hS.2 hf'
  · ext a z
    simpa using congr(a • ($h₁ z)).symm
  · ext a z
    simpa using congr(a • ($h₂ z)).symm

/-- Coefficient change of the kernel in a split short exact sequence,
expressed using its actual submodules and pointwise maps. -/
theorem of_split_kernel
    {K : Submodule R N} {K' : Submodule S N'}
    (u : K →ₗ[R] K') (v : N →ₗ[R] N') (w : Q →ₗ[R] Q')
    (g : N →ₗ[R] Q) (g' : N' →ₗ[S] Q')
    (hincl : ∀ x : K, (u x).val = v x.val)
    (hproj : ∀ x : N, w (g x) = g' (v x))
    (hv : IsBaseChange S v) (hw : IsBaseChange S w)
    (hker : LinearMap.ker g = K) (hker' : LinearMap.ker g' = K')
    (s : Q →ₗ[R] N) (hs : g.comp s = LinearMap.id) :
    IsBaseChange S u := by
  have h₁ : v.comp K.subtype = (K'.subtype.restrictScalars R).comp u :=
    LinearMap.ext fun x ↦ (hincl x).symm
  have h₂ : w.comp g = (g'.restrictScalars R).comp v := LinearMap.ext hproj
  have hex : Function.Exact K.subtype g := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, hker]
  have hex' : Function.Exact K'.subtype g' := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, hker']
  exact of_split_left_exact u v w h₁ h₂ hv hw hex K.subtype_injective s hs hex'
    K'.subtype_injective

end IsBaseChange
