import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RepresentationTheory.Semisimple

/-!
# Semisimplicity of finite adjoint-compatible representations

Stability under the adjoints makes every invariant orthogonal
complement invariant. The resulting semisimple monoid algebra module
has a finite decomposition into simple summands.
-/

noncomputable section

open scoped InnerProductSpace MonoidAlgebra

namespace QtSelection.LR.Horn

variable {G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The orthogonal complement of an invariant subspace is invariant
under an adjoint-compatible action. -/
def adjointSubrepresentationOrthogonal (ρ : Representation ℂ G E) (adj : G → G)
    (hAdj : ∀ g x y, ⟪x,ρ g y⟫_ℂ = ⟪ρ (adj g) x,y⟫_ℂ) (U : Subrepresentation ρ) :
    Subrepresentation ρ where
  toSubmodule := U.toSubmoduleᗮ
  apply_mem_toSubmodule := by
    intro g x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    rw [hAdj]
    exact hx _ (U.apply_mem_toSubmodule (adj g) hy)

end QtSelection.LR.Horn
