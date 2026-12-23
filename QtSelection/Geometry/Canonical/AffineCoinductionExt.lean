import QtSelection.Geometry.Canonical.AffineCoinductionFunctor
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Cohomology of the affine dual and module Ext

The positive cohomology objects of scalar coextension vanish exactly
when the corresponding ring-module Ext groups vanish. The comparison
uses the defining injective resolution and evaluates both cocycle and
boundary conditions on the same functionals.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Canonical

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]


local notation "F" => ModuleCat.coextendScalars (algebraMap R A)
local notation "A₀" => ModuleCat.of R A

private def coextensionHomEquiv (V : ModuleCat.{u} R) : (F).obj V ≃ (A₀ ⟶ V) where
  toFun z := ModuleCat.ofHom ((affineCoinducedEquivCoextendScalars R A V).symm z).eval
  invFun f := affineCoinducedEquivCoextendScalars R A V
    ((AffineCoinduced.linearEquiv R A V).symm f.hom)
  left_inv z := by
    apply ModuleCat.CoextendScalars.ext
    exact LinearMap.ext fun _ ↦ rfl
  right_inv f := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private theorem coextensionHomEquiv_map {V W : ModuleCat.{u} R} (f : V ⟶ W) (z : (F).obj V) :
    coextensionHomEquiv R A W ((F).map f z) = coextensionHomEquiv R A V z ≫ f :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private theorem coextensionHomEquiv_zero (V : ModuleCat.{u} R) :
    coextensionHomEquiv R A V 0 = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Vanishing of the positive affine derived dual can be expressed
equivalently in the category of extension-ring modules or via Ext
over the base ring. -/
theorem isZero_rightDerived_coextendScalars_iff_ext_subsingleton
    (V : ModuleCat.{u} R) (i : ℕ) :
    IsZero (((F).rightDerived (i + 1)).obj V) ↔ Subsingleton (Ext A₀ V (i + 1)) := by
  let I := InjectiveResolution.of V
  let C := ((F).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e := I.isoRightDerivedObj F (i + 1)
  let d₀ := I.cocomplex.d i (i + 1)
  let d₁ := I.cocomplex.d (i + 1) (i + 2)
  have hC : IsZero (((F).rightDerived (i + 1)).obj V) ↔ C.ExactAt (i + 1) :=
    ⟨fun h ↦ (exactAt_iff_isZero_homology _ _).mpr (h.of_iso e.symm),
      fun h ↦ ((exactAt_iff_isZero_homology _ _).mp h).of_iso e⟩
  rw [hC, HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2)
    (by simp) (by simp only [CochainComplex.next]; rfl), ShortComplex.moduleCat_exact_iff]
  change (∀ z : (F).obj (I.cocomplex.X (i + 1)), (F).map d₁ z = 0 →
    ∃ w : (F).obj (I.cocomplex.X i), (F).map d₀ w = z) ↔ _
  let e₀ := coextensionHomEquiv R A (I.cocomplex.X i)
  let e₁ := coextensionHomEquiv R A (I.cocomplex.X (i + 1))
  let e₂ := coextensionHomEquiv R A (I.cocomplex.X (i + 2))
  constructor
  · intro hex
    have hzero (x : Ext A₀ V (i + 1)) : x = 0 := by
      obtain ⟨f, hf, rfl⟩ := I.extMk_surjective x (i + 2) rfl
      let z := e₁.symm f
      have hz₁ : e₁ z = f := e₁.apply_symm_apply f
      have hz : (F).map d₁ z = 0 := by
        apply e₂.injective
        change coextensionHomEquiv R A _ ((F).map d₁ z) = coextensionHomEquiv R A _ 0
        rw [coextensionHomEquiv_map, coextensionHomEquiv_zero]
        exact (congrArg (· ≫ d₁) hz₁).trans hf
      obtain ⟨w, hw⟩ := hex z hz
      refine (I.extMk_eq_zero_iff f (i + 2) rfl hf i rfl).mpr ⟨e₀ w, ?_⟩
      exact (coextensionHomEquiv_map R A d₀ w).symm.trans ((congrArg e₁ hw).trans hz₁)
    exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  · intro hext z hz
    have hf : e₁ z ≫ d₁ = 0 := by
      calc
        _ = e₂ ((F).map d₁ z) := (coextensionHomEquiv_map R A d₁ z).symm
        _ = e₂ 0 := congrArg e₂ hz
        _ = 0 := coextensionHomEquiv_zero R A _
    have hx : I.extMk (e₁ z) (i + 2) rfl hf = 0 := hext.elim _ _
    obtain ⟨f, hf'⟩ := (I.extMk_eq_zero_iff _ _ rfl hf i rfl).mp hx
    refine ⟨e₀.symm f, e₁.injective ?_⟩
    calc
      _ = e₀ (e₀.symm f) ≫ d₀ := coextensionHomEquiv_map R A d₀ _
      _ = _ := (congrArg (· ≫ d₀) (e₀.apply_symm_apply f)).trans hf'

end QtSelection.Geometry.Canonical
