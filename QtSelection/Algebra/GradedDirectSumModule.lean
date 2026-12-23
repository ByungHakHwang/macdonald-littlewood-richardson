module

public import Mathlib.Algebra.Module.GradedModule

/-!
# Internal degree pieces of an external graded module
-/

@[expose] public section

noncomputable section

open DirectSum
open scoped DirectSum

namespace QtSelection.Algebra

universe u v w z

variable {R : Type u} [CommRing R] {σ : Type v} [SetLike σ R] [AddSubmonoidClass σ R]
  (A : ℕ → σ) [GradedRing A] (H : ℕ → Type w) [∀ i, AddCommGroup (H i)]
  [DirectSum.Gmodule (fun i ↦ A i) H]

/-- Recover the module over the original ring from its external grading. -/
@[instance_reducible]
def externalGradedModule : Module R (⨁ i, H i) :=
  Module.compHom _ (DirectSum.decomposeRingEquiv A).toRingHom

theorem externalGradedModule_smul_of {i j : ℕ} (p : A i) (s : H j) :
    letI := externalGradedModule A H
    (p : R) • DirectSum.of H j s =
      DirectSum.of H (i + j) (GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := H) p s) := by
  let := externalGradedModule A H
  change (decompose A (p : R)) • DirectSum.of H j s = _
  rw [DirectSum.decompose_of_mem _ p.property, DirectSum.Gmodule.of_smul_of]
  rfl

omit [GradedRing A] [DirectSum.Gmodule (fun i ↦ A i) H] in
/-- Each original homogeneous summand, as an internal additive submonoid. -/
def externalGradedModuleGrade (d : ℕ) : AddSubmonoid (⨁ i, H i) :=
  AddMonoidHom.mrange (DirectSum.of H d)

omit [GradedRing A] [DirectSum.Gmodule (fun i ↦ A i) H] in
private def externalGradedModuleSummandEquiv (d : ℕ) : H d ≃+ externalGradedModuleGrade H d := by
  let e : H d →+ externalGradedModuleGrade H d :=
    { toFun := fun s ↦ ⟨DirectSum.of H d s, ⟨s, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  exact AddEquiv.ofBijective e
    ⟨fun _ _ e ↦ DirectSum.of_injective (β := H) d (congrArg Subtype.val e),
      fun ⟨_, s, hs⟩ ↦ ⟨s, Subtype.ext hs⟩⟩

omit [GradedRing A] [DirectSum.Gmodule (fun i ↦ A i) H] in
@[no_expose]
instance externalGradedModuleDecomposition : DirectSum.Decomposition (externalGradedModuleGrade H) := by
  classical
  let e := DirectSum.map (fun d ↦ (externalGradedModuleSummandEquiv H d).toAddMonoidHom)
  refine DirectSum.Decomposition.ofAddHom (ℳ := externalGradedModuleGrade H) e ?_ ?_
  · apply DirectSum.addHom_ext
    intro d s
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, e,
      DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  · apply DirectSum.addHom_ext
    intro d s
    obtain ⟨t, rfl⟩ := (externalGradedModuleSummandEquiv H d).surjective s
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, e, DirectSum.coeAddMonoidHom_of]
    change DirectSum.map (fun i ↦ (externalGradedModuleSummandEquiv H i).toAddMonoidHom)
      (DirectSum.of H d t) = _
    rw [DirectSum.map_of]
    rfl

theorem externalGradedModuleGrade_smul :
    letI := externalGradedModule A H
    SetLike.GradedSMul A (externalGradedModuleGrade H) := by
  let := externalGradedModule A H
  refine ⟨?_⟩
  rintro i j p s hp ⟨φ, rfl⟩
  exact ⟨GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := H) (⟨p, hp⟩ : A i) φ,
    (externalGradedModule_smul_of A H ⟨p, hp⟩ φ).symm⟩

variable {H} {J : ℕ → Type z} [∀ i, AddCommGroup (J i)]
  [DirectSum.Gmodule (fun i ↦ A i) J]

/-- A degreewise additive map that intertwines homogeneous operations
is linear on the corresponding polynomial modules. -/
def externalGradedModuleMap
    (f : ∀ d, H d →+ J d)
    (hf : ∀ {a b : ℕ} (p : A a) (x : H b),
      f (a + b) (GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := H) p x) =
        GradedMonoid.GSMul.smul (A := fun i ↦ A i) (M := J) p (f b x)) :
    letI := externalGradedModule A H
    letI := externalGradedModule A J
    (⨁ i, H i) →ₗ[R] (⨁ i, J i) :=
  letI := externalGradedModule A H
  letI := externalGradedModule A J
  { DirectSum.map f with
    map_smul' := fun p x ↦ by
      change DirectSum.map f (p • x) = p • DirectSum.map f x
      induction p using DirectSum.Decomposition.inductionOn A generalizing x with
      | zero => simp
      | add p q hp hq => simp only [add_smul, map_add, hp, hq]
      | @homogeneous a p =>
        induction x using DirectSum.induction_on with
        | zero => simp
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | of b x =>
          rw [externalGradedModule_smul_of A H p, DirectSum.map_of, DirectSum.map_of,
            externalGradedModule_smul_of A J p, hf] }

end QtSelection.Algebra
