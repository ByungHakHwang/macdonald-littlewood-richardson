import QtSelection.Geometry.Polygraph.FreeSubmoduleDescent
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Prod

/-!
# Descent of projective submodules from height one

A projective submodule may be made free by adjoining a complement and
applying the free-submodule descent theorem in the product.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R M : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- Projectivity suffices to detect membership by denominator clearing at
every principal prime. -/
theorem mem_projectiveSubmodule_of_clears_away_from_primes (W : Submodule R M)
    [Module.Projective R W] (x : M) (h0 : ∃ s : R, s ≠ 0 ∧ s • x ∈ W)
    (hLoc : ∀ p : R, Prime p → ∃ s : R, ¬ p ∣ s ∧ s • x ∈ W) :
    x ∈ W := by
  let F := W →₀ R
  let f : F →ₗ[R] W := Finsupp.linearCombination R id
  obtain ⟨s, hs⟩ := (Module.projective_def (R := R) (P := W)).mp inferInstance
  have hfs (w : W) : f (s w) = w := hs w
  let C := f.ker
  let t : W × C →ₗ[R] F := s.coprod C.subtype
  let e : (W × C) ≃ₗ[R] F := LinearEquiv.ofBijective t <| by
    refine ⟨fun u v huv ↦ ?_, fun z ↦ ?_⟩
    · have hFirst : u.1 = v.1 := by
        have h := congrArg (fun z : F ↦ f z) huv
        change f (s u.1 + u.2.val) = f (s v.1 + v.2.val) at h
        simpa only [map_add, hfs, LinearMap.mem_ker.mp u.2.property,
          LinearMap.mem_ker.mp v.2.property, add_zero] using h
      exact Prod.ext hFirst (Subtype.ext (add_left_cancel (by
        change s u.1 + u.2.val = s v.1 + v.2.val at huv
        rwa [← hFirst] at huv)))
    · refine ⟨(f z, ⟨z - s (f z), ?_⟩), ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hfs, sub_self]
      · change s (f z) + (z - s (f z)) = z
        exact add_sub_cancel _ _
  let U := W.prod (⊤ : Submodule R C)
  let : Module.Free R U := Module.Free.of_equiv
    (((Submodule.prodEquiv W (⊤ : Submodule R C)).trans
      ((LinearEquiv.refl R W).prodCongr Submodule.topEquiv)).trans e).symm
  let : Module.Free R F := Module.Free.of_basis (Finsupp.basisSingleOne : Module.Basis W R F)
  have hU : (x, (0 : C)) ∈ U := by
    apply mem_freeSubmodule_of_clears_away_from_primes U (x, (0 : C))
    · obtain ⟨r, hr, hx⟩ := h0
      exact ⟨r, hr, Submodule.mem_prod.mpr ⟨hx, Submodule.mem_top⟩⟩
    · intro p hp
      obtain ⟨r, hr, hx⟩ := hLoc p hp
      exact ⟨r, hr, Submodule.mem_prod.mpr ⟨hx, Submodule.mem_top⟩⟩
  exact (Submodule.mem_prod.mp hU).1

/-- Two projective submodules of a torsion-free module agree if they agree
generically and at every principal prime. -/
theorem projectiveSubmodules_eq_of_clears_away_from_primes (I J : Submodule R M)
    [Module.Projective R I] [Module.Projective R J]
    (h0 : ∀ x : M,
      (x ∈ I → ∃ s : R, s ≠ 0 ∧ s • x ∈ J) ∧ (x ∈ J → ∃ s : R, s ≠ 0 ∧ s • x ∈ I))
    (hLoc : ∀ (p : R), Prime p → ∀ x : M,
      (x ∈ I → ∃ s : R, ¬ p ∣ s ∧ s • x ∈ J) ∧ (x ∈ J → ∃ s : R, ¬ p ∣ s ∧ s • x ∈ I)) :
    I = J := by
  apply le_antisymm
  · intro x hx
    exact mem_projectiveSubmodule_of_clears_away_from_primes J x ((h0 x).1 hx)
      fun p hp ↦ (hLoc p hp x).1 hx
  · intro x hx
    exact mem_projectiveSubmodule_of_clears_away_from_primes I x ((h0 x).2 hx)
      fun p hp ↦ (hLoc p hp x).2 hx

end QtSelection.Geometry.Polygraph
