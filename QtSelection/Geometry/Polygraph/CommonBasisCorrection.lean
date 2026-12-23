import QtSelection.Geometry.Polygraph.PrimeBasisDescent
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Recovering a common basis lift from its local corrections
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R M γ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup M] [Module R M] (I J : Submodule R M)

/-- To put a quotient-basis representative in an intersection of arranged submodules,
it suffices to have corrections off every prime divisor, provided the image of the
kernel has the indicated free basis and the intersection quotient is torsion-free. -/
theorem exists_correction_of_clearing_away_from_primes
    [Module.IsTorsionFree R (M ⧸ I)] (c : γ → M ⧸ I)
    (hI : LinearIndependent R c)
    (hC : J.map I.mkQ = Submodule.span R (Set.range c)) (q : M)
    (h0 : ∃ s : R, s ≠ 0 ∧ s • q ∈ I ⊔ J)
    (hLoc : ∀ p : R, Prime p → ∃ s : R, ¬p ∣ s ∧ s • q ∈ I ⊔ J) :
    ∃ a ∈ I, q - a ∈ J := by
  let F := FractionRing R
  let D := nonZeroDivisors R
  let N := M ⧸ I
  let f := LocalizedModule.mkLinearMap D N
  let x : N := I.mkQ q
  let W := Submodule.span R (Set.range c)
  let U := Submodule.span F (Set.range fun i ↦ f (c i))
  have hW : W ≤ (U.restrictScalars R).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have hf : Function.Injective f := by
    apply (IsLocalizedModule.injective_iff_isRegular D f).mpr
    intro s
    exact (IsRegular.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)).isSMulRegular
  have hs (r : R) (y : N) : f (r • y) = (algebraMap R F r) • f y := by
    rw [map_smul, algebraMap_smul]
  have hIF : LinearIndependent F (fun i ↦ f (c i)) :=
    hI.of_isLocalizedModule F D f
  have hFrac (r : R) (hr : r • q ∈ I ⊔ J) : r • x ∈ W := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hr
    have he := congrArg I.mkQ hab
    have hza : I.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero (p := I)).mpr ha
    rw [map_add, hza, zero_add, map_smul] at he
    change r • I.mkQ q ∈ Submodule.span R (Set.range c)
    rw [← he, ← hC]
    exact ⟨b, hb, rfl⟩
  have hGF : f x ∈ U := by
    obtain ⟨r, hr, hq⟩ := h0
    have hqF : f (r • x) ∈ U := hW (hFrac r hq)
    rw [hs] at hqF
    have hn : algebraMap R F r ≠ 0 := fun he ↦
      hr (IsFractionRing.injective R F (he.trans (map_zero _).symm))
    have hh := U.smul_mem (algebraMap R F r)⁻¹ hqF
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
  have hqW : x ∈ W :=
    mem_span_of_clears_away_from_primes f.toAddMonoidHom hf hs c hIF x hGF fun p hp ↦ by
      obtain ⟨s, hs, hq⟩ := hLoc p hp
      exact ⟨s, hs, hFrac s hq⟩
  obtain ⟨b, hb, hbx⟩ : x ∈ J.map I.mkQ := by rw [hC]; exact hqW
  refine ⟨q - b, ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hbx]
    exact sub_self x
  · rw [sub_sub_cancel]
    exact hb

end QtSelection.Geometry.Polygraph
