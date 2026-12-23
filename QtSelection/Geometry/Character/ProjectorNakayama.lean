import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Lifting vanishing of a projector from the residue module

A finite image of an idempotent lives inside the maximal ideal times
itself whenever its projector vanishes on the residue module.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Character

universe u

variable {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- An idempotent on a finite module over a local ring vanishes if the
induced map on the residue module vanishes. -/
theorem idempotent_eq_zero_of_residue_zero (P : M →ₗ[R] M) (hP : P.comp P = P)
    (hResidue : ∀ x, (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).mkQ (P x) = 0) :
    P = 0 := by
  let m := IsLocalRing.maximalIdeal R
  have hRange : P.range ≤ m • ⊤ := by
    rintro _ ⟨x, rfl⟩
    have h : P x ∈ LinearMap.ker ((m • (⊤ : Submodule R M)).mkQ) := hResidue x
    rwa [Submodule.ker_mkQ] at h
  have hMap : P.range.map P = P.range := by
    rw [← LinearMap.range_comp, hP]
  have hLe : P.range ≤ m • P.range := by
    calc
      P.range = P.range.map P := hMap.symm
      _ ≤ (m • (⊤ : Submodule R M)).map P := Submodule.map_mono hRange
      _ = m • P.range := by rw [Submodule.map_smul'', Submodule.map_top]
  have hJac : m ≤ Ideal.jacobson (⊥ : Ideal R) := IsLocalRing.maximalIdeal_le_jacobson _
  exact LinearMap.range_eq_bot.mp
    (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m P.range (Submodule.fg_range P) hLe hJac)

end QtSelection.Geometry.Character
