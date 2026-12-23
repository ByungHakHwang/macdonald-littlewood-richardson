import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# A finite module that vanishes after localization

Finitely many annihilating denominators can be replaced by their
product. This permits shrinking a neighborhood of a prime when
testing finite kernels and cokernels.
-/

open IsLocalizedModule LocalizedModule

namespace QtSelection.Algebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- If a finite module vanishes after localization, one denominator annihilates the whole module. -/
theorem exists_common_annihilator_of_localized_subsingleton (S : Submonoid R) (f : M →ₗ[R] N)
    [IsLocalizedModule S f] [Module.Finite R M] [Subsingleton N] :
    ∃ s : S, ∀ m : M, (s : R) • m = 0 := by
  classical
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := M)
  have h (g : G) : ∃ s : S, (s : R) • (g : M) = 0 :=
    (IsLocalizedModule.eq_zero_iff S f).mp (Subsingleton.elim _ _)
  choose d hd using h
  let s : S := ∏ g : G, d g
  let F := LinearMap.lsmul R M (s : R)
  have hK : (⊤ : Submodule R M) ≤ LinearMap.ker F := by
    rw [← hG]
    apply Submodule.span_le.mpr
    intro g hg
    change (s : R) • g = 0
    let i : G := ⟨g, hg⟩
    have hh : (d i : R) ∣ (s : R) := by
      exact map_dvd S.subtype (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
    obtain ⟨c, hc⟩ := hh
    rw [hc, mul_comm, mul_smul, hd i, smul_zero]
  exact ⟨s, fun m => hK (Submodule.mem_top)⟩

end QtSelection.Algebra
