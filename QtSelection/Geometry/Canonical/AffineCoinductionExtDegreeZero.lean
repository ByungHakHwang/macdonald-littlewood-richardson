import QtSelection.Geometry.Canonical.AffineCoinduction
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Ext in degree zero with its coinduced algebra action
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace QtSelection.Geometry.Canonical

universe u

variable {R A V : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V]

/-- Degree-zero Ext of an affine algebra has the ordinary coinduced underlying module. -/
def affineCoinducedExtZeroEquiv :
    AffineCoinduced R A V ≃ₗ[R] Ext (ModuleCat.of R A) (ModuleCat.of R V) 0 := by
  let e : (ModuleCat.of R A ⟶ ModuleCat.of R V) ≃ₗ[R] (A →ₗ[R] V) :=
    ModuleCat.homLinearEquiv
  exact (AffineCoinduced.linearEquiv R A V).trans (e.symm.trans (Ext.linearEquiv₀ (R := R)).symm)

@[simp] theorem affineCoinducedExtZeroEquiv_apply (x : AffineCoinduced R A V) :
    affineCoinducedExtZeroEquiv x = Ext.mk₀ (ModuleCat.ofHom x.eval) := rfl

/-- Multiplication on the coinduced module is precomposition by algebra multiplication on Ext. -/
theorem affineCoinducedExtZeroEquiv_smul (a : A) (x : AffineCoinduced R A V) :
    affineCoinducedExtZeroEquiv (a • x) =
      (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mul R A a))).comp (affineCoinducedExtZeroEquiv x) (by omega) := by
  rw [affineCoinducedExtZeroEquiv_apply, affineCoinducedExtZeroEquiv_apply, Ext.mk₀_comp_mk₀]
  rfl

/-- An Ext-zero comparison compatible with precomposition by algebra
multiplication upgrades to an equivalence over the affine algebra. -/
def affineCoinducedEquivOfExtZero
    {L : Type u} [AddCommGroup L] [Module R L] [Module A L]
    (e : Ext (ModuleCat.of R A) (ModuleCat.of R V) 0 ≃ₗ[R] L)
    (h : ∀ (a : A) (x : Ext (ModuleCat.of R A) (ModuleCat.of R V) 0),
      e ((Ext.mk₀ (ModuleCat.ofHom (LinearMap.mul R A a))).comp x (by omega)) = a • e x) :
    AffineCoinduced R A V ≃ₗ[A] L where
  toAddEquiv := (affineCoinducedExtZeroEquiv.trans e).toAddEquiv
  map_smul' a x := by
    change e (affineCoinducedExtZeroEquiv (a • x)) = a • e (affineCoinducedExtZeroEquiv x)
    rw [affineCoinducedExtZeroEquiv_smul, h]

end QtSelection.Geometry.Canonical
