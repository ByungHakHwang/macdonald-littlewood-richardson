module

public import QtSelection.Algebra.GradedDirectSumModule

/-!
# Ring actions on external graded modules

Degreewise additive ring actions that commute with homogeneous scalar
multiplication induce a ring action on the associated ordinary module.
-/

@[expose] public section

noncomputable section

open DirectSum
open scoped DirectSum

namespace QtSelection.Algebra

universe u v w z

variable {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubmonoidClass σ R]
  (A : ℕ → σ) [GradedRing A] {H : ℕ → Type w} [∀ i, AddCommGroup (H i)]
  [DirectSum.Gmodule (fun i ↦ A i) H] {B : Type z} [Semiring B]

variable (ρ : ∀ i, B →+* AddMonoid.End (H i))
  (hρ : ∀ (b : B) {i j : ℕ} (p : A i) (x : H j),
    ρ (i + j) b (GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := H) p x) =
      GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := H) p (ρ j b x))

/-- A ring acting compatibly on the homogeneous summands acts linearly on
their direct sum over the original scalar ring. -/
def externalGradedModuleEndHom :
    letI := externalGradedModule A H
    B →+* Module.End R (⨁ i, H i) := by
  letI := externalGradedModule A H
  let E (b : B) : Module.End R (⨁ i, H i) :=
    externalGradedModuleMap A (fun i ↦ ρ i b) (hρ b)
  have hE (b : B) (i : ℕ) (x : H i) : E b (DirectSum.of H i x) = DirectSum.of H i (ρ i b x) :=
    DirectSum.map_of _ _ _
  refine { toFun := E, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }
  · apply LinearMap.toAddMonoidHom_injective
    apply DirectSum.addHom_ext
    intro i x
    change E 1 (DirectSum.of H i x) = DirectSum.of H i x
    simp only [hE, map_one, AddMonoid.End.one_apply]
  · intro a b
    apply LinearMap.toAddMonoidHom_injective
    apply DirectSum.addHom_ext
    intro i x
    change E (a * b) (DirectSum.of H i x) = E a (E b (DirectSum.of H i x))
    calc
      _ = DirectSum.of H i (ρ i (a * b) x) := hE _ _ _
      _ = DirectSum.of H i (ρ i a (ρ i b x)) :=
        congrArg (fun g : AddMonoid.End (H i) ↦ DirectSum.of H i (g x)) ((ρ i).map_mul a b)
      _ = _ := (hE a i _).symm.trans (congrArg (E a) (hE b i x).symm)
  · apply LinearMap.toAddMonoidHom_injective
    apply DirectSum.addHom_ext
    intro i x
    change E 0 (DirectSum.of H i x) = 0
    simp only [hE, map_zero, AddMonoid.End.zero_apply]
  · intro a b
    apply LinearMap.toAddMonoidHom_injective
    apply DirectSum.addHom_ext
    intro i x
    change E (a + b) (DirectSum.of H i x) = E a (DirectSum.of H i x) + E b (DirectSum.of H i x)
    simp only [hE, (ρ i).map_add]
    exact map_add (DirectSum.of H i) (ρ i a x) (ρ i b x)

/-- On one summand the induced action is the given degreewise action. -/
@[simp]
theorem externalGradedModuleEndHom_apply_of (b : B) (i : ℕ) (x : H i) :
    externalGradedModuleEndHom A ρ hρ b (DirectSum.of H i x) = DirectSum.of H i (ρ i b x) :=
  DirectSum.map_of _ _ _

end QtSelection.Algebra
