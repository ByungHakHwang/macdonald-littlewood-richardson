import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change and fixed subalgebras

A linear retraction survives tensoring with any coefficient algebra. Over a
field, an injective algebra map into a finite-dimensional fixed subalgebra
is an isomorphism if the dimensions agree.
-/

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

section BaseChange

variable {R A C : Type*} [CommSemiring R] [Semiring A] [Semiring C]
  [Algebra R A] [Algebra R C]

/-- The tensor of a linear retraction with the identity retracts the base changed algebra map. -/
theorem tensorProduct_map_leftInverse (T : Type*) [Semiring T] [Algebra R T]
    (f : A →ₐ[R] C) (g : C →ₗ[R] A) (h : Function.LeftInverse g f) :
    Function.LeftInverse
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : T →ₗ[R] T) g)
      (Algebra.TensorProduct.map (AlgHom.id R T) f) := by
  have hgf : g.comp f.toLinearMap = LinearMap.id := LinearMap.ext h
  have hcomp :
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : T →ₗ[R] T) g).comp
        (Algebra.TensorProduct.map (AlgHom.id R T) f).toLinearMap = LinearMap.id := by
    rw [Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
      ← TensorProduct.AlgebraTensorModule.map_comp, LinearMap.id_comp, hgf,
      TensorProduct.AlgebraTensorModule.map_id]
  exact fun x ↦ LinearMap.congr_fun hcomp x

/-- A split injection of algebras remains injective under arbitrary scalar extension. -/
theorem tensorProduct_map_injective_of_leftInverse (T : Type*) [Semiring T] [Algebra R T]
    (f : A →ₐ[R] C) (g : C →ₗ[R] A) (h : Function.LeftInverse g f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R T) f) :=
  (tensorProduct_map_leftInverse T f g h).injective

end BaseChange

section FixedPoints

variable {R C : Type*} [CommSemiring R] [Semiring C] [Algebra R C]

variable {ι : Sort*}

/-- The subalgebra fixed by each endomorphism in a family. -/
def fixedSubalgebra (act : ι → C →ₐ[R] C) : Subalgebra R C :=
  ⨅ i, AlgHom.equalizer (act i) (AlgHom.id R C)

@[simp]
theorem mem_fixedSubalgebra (act : ι → C →ₐ[R] C) {x : C} :
    x ∈ fixedSubalgebra act ↔ ∀ i, act i x = x := by
  simp [fixedSubalgebra, AlgHom.mem_equalizer]

end FixedPoints

section FixedSubalgebra

variable {K A C : Type*} [Field K] [Ring A] [Ring C] [Algebra K A] [Algebra K C]

/-- An injective algebra map whose image lies in a finite-dimensional subalgebra of
the same dimension gives an equivalence with that subalgebra. -/
noncomputable def algEquivToSubalgebraOfFinrank (S : Subalgebra K C) [FiniteDimensional K S]
    (f : A →ₐ[K] C) (hf : Function.Injective f) (hS : ∀ a, f a ∈ S)
    (hdim : Module.finrank K S = Module.finrank K A) : A ≃ₐ[K] S := by
  let g := f.codRestrict S hS
  have hg : Function.Injective g := (f.injective_codRestrict S hS).mpr hf
  letI : FiniteDimensional K A := FiniteDimensional.of_injective g.toLinearMap hg
  exact AlgEquiv.ofBijective g
    ⟨hg, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := g.toLinearMap) hdim.symm).mp hg⟩

@[simp]
theorem coe_algEquivToSubalgebraOfFinrank_apply (S : Subalgebra K C) [FiniteDimensional K S]
    (f : A →ₐ[K] C) (hf : Function.Injective f) (hS : ∀ a, f a ∈ S)
    (hdim : Module.finrank K S = Module.finrank K A) (a : A) :
    (algEquivToSubalgebraOfFinrank S f hf hS hdim a : C) = f a :=
  rfl

variable {ι : Sort*}

/-- An injective algebra map onto a fixed subalgebra can be recognized by dimension. -/
noncomputable def algEquivToFixedSubalgebraOfFinrank (act : ι → C →ₐ[K] C)
    [FiniteDimensional K (fixedSubalgebra act)] (f : A →ₐ[K] C) (hf : Function.Injective f)
    (hfixed : ∀ i a, act i (f a) = f a)
    (hdim : Module.finrank K (fixedSubalgebra act) = Module.finrank K A) :
    A ≃ₐ[K] fixedSubalgebra act :=
  algEquivToSubalgebraOfFinrank _ f hf (fun a ↦ (mem_fixedSubalgebra act).mpr (fun i ↦ hfixed i a))
    hdim

@[simp]
theorem coe_algEquivToFixedSubalgebraOfFinrank_apply (act : ι → C →ₐ[K] C)
    [FiniteDimensional K (fixedSubalgebra act)] (f : A →ₐ[K] C) (hf : Function.Injective f)
    (hfixed : ∀ i a, act i (f a) = f a)
    (hdim : Module.finrank K (fixedSubalgebra act) = Module.finrank K A) (a : A) :
    (algEquivToFixedSubalgebraOfFinrank act f hf hfixed hdim a : C) = f a :=
  rfl

end FixedSubalgebra

end QtSelection.Geometry.MonomialChart.Atlas
