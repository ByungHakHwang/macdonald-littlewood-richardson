import QtSelection.Geometry.Canonical.CochainLinearDual
import QtSelection.Geometry.Canonical.SchemeModuleDualHomStalk
import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkExact
import QtSelection.Geometry.Canonical.SchemeModuleReflectedInternalHom

/-!
# Ext from the literal stalk of a sheaf dual complex
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex CochainComplex.HomComplex

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The homology of the sheaf dual complex at the actual stalk computes Ext
when the augmented complex gives a bounded-above projective resolution at
that stalk, and internal Hom evaluates isomorphically in each degree. -/
def schemeModuleStalkExtEquiv
    (x : X) (K : CochainComplex X.Modules ℤ) (A N : X.Modules) (d : ℤ)
    (π : K ⟶ (CochainComplex.singleFunctor X.Modules 0).obj A) [QuasiIso π]
    [CochainComplex.IsStrictlyLE (((schemeModuleStalkFunctor X x).mapHomologicalComplex (.up ℤ)).obj K) d]
    [∀ i : ℤ, Projective (schemeModuleStalk (K.X i) x)]
    (v : schemeModuleStalk N x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) (n : ℕ) :
    Ext (schemeModuleStalk A x) (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) n
      ≃ₗ[X.presheaf.stalk x] schemeModuleStalk ((schemeModuleReflectedInternalHom K N).homology n) x := by
  let R := X.presheaf.stalk x
  let F := schemeModuleStalkFunctor X x
  let F₁ := F.mapHomologicalComplex (.up ℤ)
  let L := schemeModuleReflectedInternalHom K N
  let Kₓ := F₁.obj K
  let Lₓ := F₁.obj L
  let Aₓ := schemeModuleStalk A x
  let B := ModuleCat.of R R
  let πₓ : Kₓ ⟶ (singleFunctor (ModuleCat.{u} R) 0).obj Aₓ :=
    F₁.map π ≫ (F.mapCochainComplexSingleFunctor 0).hom.app A
  let _ : QuasiIso πₓ := inferInstance
  let _ : CochainComplex.IsStrictlyLE Kₓ d := inferInstanceAs
    (CochainComplex.IsStrictlyLE (((schemeModuleStalkFunctor X x).mapHomologicalComplex (.up ℤ)).obj K) d)
  let _ (i : ℤ) : Projective (Kₓ.X i) := inferInstanceAs (Projective (schemeModuleStalk (K.X i) x))
  let p (i : ℤ) : Lₓ.X i ≃ₗ[R] Module.Dual R (Kₓ.X (-i)) :=
    (LinearEquiv.ofBijective (schemeModuleInternalHomStalkEval (K.X (-i)) N x) (hEval (-i))).trans
      (LinearEquiv.congrRight v)
  have hp (i : ℤ) (f : Lₓ.X i) : p (i + 1) (Lₓ.d i (i + 1) f) =
      (Kₓ.d (-(i + 1)) (-i)).hom.dualMap (p i f) := by
    apply LinearMap.ext
    intro m
    change v (schemeModuleInternalHomStalkEval (K.X (-(i + 1))) N x
        (schemeModuleStalkMap x (L.d i (i + 1)) f) m) =
      v (schemeModuleInternalHomStalkEval (K.X (-i)) N x f
        (schemeModuleStalkMap x (K.d (-(i + 1)) (-i)) m))
    rw [schemeModuleReflectedInternalHom_d]
    exact congrArg v (LinearMap.congr_fun
      (schemeModuleInternalHomStalkEval_precomp (N := N) (K.d (-(i + 1)) (-i)) x f) m)
  let cmp := cochainLinearDualIso Kₓ ≪≫ (cochainLinearDualIso_of_adjoint Kₓ Lₓ p hp).symm
  let e₁ := extLinearEquivOfBoundedProjectiveQuasiIso R Kₓ d Aₓ B n πₓ
  let e₂ := (homologyLinearEquiv R Kₓ ((singleFunctor (ModuleCat.{u} R) 0).obj B) n).symm
  let e₃ := (HomologicalComplex.homologyMapIso cmp n).toLinearEquiv
  let e₄ : Lₓ.homology n ≅ F.obj (L.homology n) := (L.sc n).mapHomologyIso F
  exact e₁.trans (e₂.trans (e₃.trans e₄.toLinearEquiv))

end QtSelection.Geometry.Canonical
