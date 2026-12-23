import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Ext of finite powers and free modules over a quotient

Contravariant Ext of a finite power is a finite power of the Ext module.
A chosen basis realizes the same comparison for a free module over the
coefficient algebra, viewed over the base ring.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace QtSelection.Geometry.Canonical

universe u

variable {R : Type u} [CommRing R] {I : Type u} [Fintype I]

/-- The inclusion of a coordinate module in the product. -/
def modulePiCoordinateInclusion (M : I → ModuleCat.{u} R) (i : I) :
    M i ⟶ ModuleCat.of R (∀ j, M j) := by
  classical
  exact ModuleCat.ofHom (LinearMap.single R (fun j => M j) i)

private def finiteModulePiBicone (M : I → ModuleCat.{u} R) : Bicone M := by
  classical
  exact {
    pt := ModuleCat.of R (∀ i, M i)
    π := fun i => ModuleCat.ofHom (LinearMap.proj i)
    ι := modulePiCoordinateInclusion M
    ι_π := fun i j => by
      split_ifs with h
      · subst j
        apply ModuleCat.hom_ext
        exact LinearMap.proj_comp_single_same R (fun j => M j) i
      · apply ModuleCat.hom_ext
        exact LinearMap.proj_comp_single_ne R (fun j => M j) j i (fun e => h e.symm) }

private def finiteModulePiBiconeIsBilimit (M : I → ModuleCat.{u} R) :
    (finiteModulePiBicone M).IsBilimit := by
  classical
  apply isBilimitOfTotal
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  change (∑ i, Pi.single i (x i)) = x
  exact Finset.univ_sum_single x

/-- The Ext module of a finite product in the first variable is the product
of the individual Ext modules. The comparison takes restrictions along
the coordinate inclusions. -/
def extFinitePiLinearEquiv (M : I → ModuleCat.{u} R) (N : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R (∀ i, M i)) N n ≃ₗ[R] ∀ i, Ext (M i) N n where
  toAddEquiv := Ext.biproductAddEquiv (finiteModulePiBiconeIsBilimit M) N n
  map_smul' r x := by
    funext i
    exact Ext.comp_smul (Ext.mk₀ ((finiteModulePiBicone M).ι i)) x (zero_add n) r

/-- A finite free module over an algebra, viewed over the base ring, has
one copy of the algebra's Ext module for each element of the chosen basis. -/
def extOfFiniteFreeAlgebraLinearEquiv {S M : Type u} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (b : Module.Basis I S M) (N : ModuleCat.{u} R) (n : ℕ) :
    Ext (ModuleCat.of R M) N n ≃ₗ[R] I → Ext (ModuleCat.of R S) N n := by
  let e : ModuleCat.of R M ≅ ModuleCat.of R (I → S) :=
    (b.equivFun.restrictScalars R).toModuleIso
  let F := (linearExtFunctor R (ModuleCat.{u} R) n).flip.obj N
  exact ((F.mapIso e.op.symm).toLinearEquiv).trans
    (extFinitePiLinearEquiv (fun _ : I => ModuleCat.of R S) N n)

/-- Ext coordinates along a basis are computed by the inclusion of each
rank-one free summand. -/
theorem extOfFiniteFreeAlgebraLinearEquiv_apply {S M : Type u} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (b : Module.Basis I S M) (N : ModuleCat.{u} R) (n : ℕ)
    (x : Ext (ModuleCat.of R M) N n) (i : I) :
    extOfFiniteFreeAlgebraLinearEquiv b N n x i =
      (Ext.mk₀ (ModuleCat.ofHom ((LinearMap.toSpanSingleton S M (b i)).restrictScalars R))).comp
        x (zero_add n) := by
  classical
  let incl : ModuleCat.of R S ⟶ ModuleCat.of R (I → S) :=
    modulePiCoordinateInclusion (fun _ : I => ModuleCat.of R S) i
  let e : ModuleCat.of R M ≅ ModuleCat.of R (I → S) :=
    (b.equivFun.restrictScalars R).toModuleIso
  change (Ext.mk₀ incl).comp ((Ext.mk₀ e.inv).comp x (zero_add n)) (zero_add n) = _
  rw [Ext.mk₀_comp_mk₀_assoc]
  congr 2
  ext s
  change b.equivFun.symm (Pi.single i s) = s • b i
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · simp

end QtSelection.Geometry.Canonical
