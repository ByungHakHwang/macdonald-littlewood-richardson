import QtSelection.Geometry.Polygraph.CommonBasisCorrection
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Equality of free submodules checked at height one
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R M : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- Membership in a free submodule descends from the fraction field and
localizations away from each prime divisor. -/
theorem mem_freeSubmodule_of_clears_away_from_primes (W : Submodule R M) [Module.Free R W]
    (x : M) (h0 : ∃ s : R, s ≠ 0 ∧ s • x ∈ W)
    (hLoc : ∀ p : R, Prime p → ∃ s : R, ¬p ∣ s ∧ s • x ∈ W) :
    x ∈ W := by
  let F := FractionRing R
  let D := nonZeroDivisors R
  let f := LocalizedModule.mkLinearMap D M
  let B := Module.Free.chooseBasis R W
  let b := W.subtype ∘ B
  let U := Submodule.span F (Set.range fun i ↦ f (b i))
  have hW : W = Submodule.span R (Set.range b) := by
    rw [show Set.range b = W.subtype '' Set.range B from Set.range_comp W.subtype B,
      ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hWF : W ≤ (U.restrictScalars R).comap f := by
    rw [hW]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have hf : Function.Injective f := by
    apply (IsLocalizedModule.injective_iff_isRegular D f).mpr
    intro s
    exact (IsRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)).isSMulRegular
  have hs (r : R) (y : M) : f (r • y) = (algebraMap R F r) • f y := by
    rw [map_smul, algebraMap_smul]
  have hI : LinearIndependent R b :=
    B.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  have hIF : LinearIndependent F (fun i ↦ f (b i)) := hI.of_isLocalizedModule F D f
  have hF : f x ∈ U := by
    obtain ⟨r, hr, hx⟩ := h0
    have h := hWF hx
    change f (r • x) ∈ U at h
    rw [hs] at h
    have hn : algebraMap R F r ≠ 0 := fun he ↦
      hr (IsFractionRing.injective R F (he.trans (map_zero _).symm))
    have hInv := U.smul_mem (algebraMap R F r)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hInv
  rw [hW]
  exact mem_span_of_clears_away_from_primes f.toAddMonoidHom hf hs b hIF x hF fun p hp ↦ by
    obtain ⟨s, hs₀, hs₁⟩ := hLoc p hp
    exact ⟨s, hs₀, hW ▸ hs₁⟩

end QtSelection.Geometry.Polygraph
