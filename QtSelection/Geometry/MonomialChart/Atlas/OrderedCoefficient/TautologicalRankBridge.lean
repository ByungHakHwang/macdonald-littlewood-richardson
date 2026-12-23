module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Flat.LocallyFree

/-!
# A rank criterion for split inclusions of finite flat algebras

A linear retraction between finite flat modules of the same stalk rank is
bijective. An algebra map with such a retraction is consequently an
isomorphism onto any containing subalgebra of that rank.
-/

@[expose] public section

namespace QtSelection.Geometry.MonomialChart.Atlas

section Linear

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
  [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Flat R N]

/-- A split inclusion of finite flat modules of equal stalk rank is bijective. -/
theorem splitLinearMap_bijective_of_rankAtStalk_eq (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (hsplit : Function.LeftInverse g f)
    (hrank : Module.rankAtStalk (R := R) M = Module.rankAtStalk N) :
    Function.Bijective f := by
  have hg : Function.Bijective g := Module.bijective_of_surjective_of_rankAtStalk_eq
    hsplit.surjective (fun m _ ↦ congrFun hrank.symm ⟨m, inferInstance⟩)
  exact ⟨hsplit.injective, fun y ↦ ⟨g y, hg.injective (hsplit (g y))⟩⟩

end Linear

variable {R A C : Type*} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
  [finiteA : Module.Finite R A] [flatA : Module.Flat R A]
variable (B : Subalgebra R C) [finiteB : Module.Finite R B] [flatB : Module.Flat R B]
variable (f : A →ₐ[R] C) (g : C →ₗ[R] A)
  (hsplit : Function.LeftInverse g f) (hmem : ∀ a, f a ∈ B)
  (hrank : Module.rankAtStalk (R := R) A = Module.rankAtStalk B)

/-- A split algebra inclusion is an isomorphism onto a containing finite flat subalgebra
when the source and subalgebra have equal stalk rank. -/
noncomputable def subalgebraEquivOfSplitOfRankAtStalk_eq : A ≃ₐ[R] B :=
  AlgEquiv.ofBijective (f.codRestrict B hmem)
    (splitLinearMap_bijective_of_rankAtStalk_eq (f.codRestrict B hmem).toLinearMap
      (g.comp B.val.toLinearMap) hsplit hrank)

@[simp]
theorem subalgebraEquivOfSplitOfRankAtStalk_eq_apply (a : A) :
    (subalgebraEquivOfSplitOfRankAtStalk_eq B f g hsplit hmem hrank a : C) = f a :=
  rfl

@[simp]
theorem subalgebraEquivOfSplitOfRankAtStalk_eq_symm_apply (b : B) :
    (subalgebraEquivOfSplitOfRankAtStalk_eq B f g hsplit hmem hrank).symm b = g (b : C) := by
  let e := subalgebraEquivOfSplitOfRankAtStalk_eq B f g hsplit hmem hrank
  calc
    e.symm b = g (f (e.symm b)) := (hsplit _).symm
    _ = g (b : C) := congrArg g (congrArg Subtype.val (e.apply_symm_apply b))

end QtSelection.Geometry.MonomialChart.Atlas
