import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Semisimple

/-!
# Full endomorphism algebra of a simple complex representation

An endomorphism of a simple module is scalar by the existence of a
complex eigenvalue. Jacobson density then realizes every complex
endomorphism by a finite linear combination of actions.
-/

noncomputable section

open scoped MonoidAlgebra

namespace QtSelection.LR.Horn

variable {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V]
  [Module ℂ V] [Module A V] [IsScalarTower ℂ A V] [SMulCommClass ℂ A V]
  [FiniteDimensional ℂ V] [IsSimpleModule A V]

private def scalarModuleEnd (c : ℂ) : Module.End A V where
  toFun x := c • x
  map_add' x y := smul_add c x y
  map_smul' a x := smul_comm c a x

/-- All endomorphisms of a simple finite complex module are scalar. -/
theorem exists_scalarModuleEnd_eq (f : Module.End A V) : ∃ c : ℂ, f = scalarModuleEnd c := by
  let _ : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars ℂ)
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  let g := f - scalarModuleEnd c
  have hKer : v ∈ LinearMap.ker g := by
    change f v - c • v = 0
    exact sub_eq_zero.mpr hv.apply_eq_smul
  have ht : LinearMap.ker g = ⊤ := by
    rcases eq_bot_or_eq_top (LinearMap.ker g) with h | h
    · exact (hv.2 ((Submodule.mem_bot A).mp (h ▸ hKer))).elim
    · exact h
  have hg : g = 0 := LinearMap.ker_eq_top.mp ht
  exact ⟨c,sub_eq_zero.mp hg⟩

/-- Every complex-linear endomorphism of a simple finite complex
module is realized by an element of its acting algebra. -/
theorem exists_algebra_action_eq_simpleEnd (T : Module.End ℂ V) :
    ∃ a : A, ∀ x, T x = a • x := by
  classical
  let S : Module.End (Module.End A V) V :=
    { toFun := T
      map_add' := map_add T
      map_smul' := by
        intro f x
        obtain ⟨c,rfl⟩ := exists_scalarModuleEnd_eq f
        exact map_smul T c x }
  let b := Module.finBasis ℂ V
  obtain ⟨a,ha⟩ := jacobson_density S (Finset.univ.image b)
  let Ta : Module.End ℂ V :=
    { toFun := fun x ↦ a • x
      map_add' := smul_add a
      map_smul' := fun c x ↦ smul_comm a c x }
  have hEq : T = Ta := b.ext (fun i ↦ ha _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  exact ⟨a,fun x ↦ congrArg (fun M : Module.End ℂ V ↦ M x) hEq⟩

variable {G E : Type*} [Monoid G] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The monoid algebra homomorphism of a simple complex
representation is surjective onto complex endomorphisms. -/
theorem representation_asAlgebraHom_surjective_of_simple (ρ : Representation ℂ G E)
    (hSimple : IsSimpleModule ℂ[G] ρ.asModule) : Function.Surjective ρ.asAlgebraHom := by
  let _ : IsSimpleModule ℂ[G] ρ.asModule := hSimple
  intro T
  obtain ⟨a,ha⟩ := exists_algebra_action_eq_simpleEnd (A := ℂ[G])
    (V := ρ.asModule) (ρ.asModuleEquiv.symm.toLinearMap.comp (T.comp ρ.asModuleEquiv.toLinearMap))
  refine ⟨a,LinearMap.ext fun x ↦ ?_⟩
  have h := congrArg ρ.asModuleEquiv (ha (ρ.asModuleEquiv.symm x))
  simpa using h.symm

end QtSelection.LR.Horn
