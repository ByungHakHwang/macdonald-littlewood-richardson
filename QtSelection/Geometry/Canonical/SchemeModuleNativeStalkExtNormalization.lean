import QtSelection.Geometry.Canonical.SchemeModuleStalkExtNaturality
import QtSelection.Geometry.Canonical.CochainLinearDualExtBaseChange

/-!
# The native stalk Ext comparison normalized by its degree-zero resolution
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open HomologicalComplex CochainComplex

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}} (x : X)

local notation "S" => X.presheaf.stalk x
local notation "F" => schemeModuleStalkFunctor X x
local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)

/-- The actual native stalk complex of a reflected internal Hom is the
reflected linear dual in a stalk frame whenever pairing is perfect. -/
def schemeModuleStalkReflectedDualIso (K : CochainComplex X.Modules ℤ)
    (N : X.Modules) (v : schemeModuleStalk N x ≃ₗ[S] S)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) :
    (F₁).obj (schemeModuleReflectedInternalHom K N) ≅ cochainLinearDual ((F₁).obj K) :=
  let K₀ : CochainComplex (ModuleCat.{u} S) ℤ := (F₁).obj K
  let L₀ : CochainComplex (ModuleCat.{u} S) ℤ := (F₁).obj (schemeModuleReflectedInternalHom K N)
  let p (i : ℤ) : L₀.X i ≃ₗ[S] Module.Dual S (K₀.X (-i)) :=
    schemeModuleReflectedStalkPairing (X := X) x K N v hEval i
  cochainLinearDualIso_of_adjoint K₀ L₀ p (schemeModuleReflectedStalkPairing_d (X := X) x K N v hEval)

/-- The literal stalk Ext comparison with its degree-zero identification
induced from the cohomology isomorphism of the sheaf complex. -/
def schemeModuleNativeStalkExtFromResolutionEquiv
    (K : CochainComplex X.Modules ℤ) (A N : X.Modules) (d : ℤ) (e : K.homology 0 ≅ A)
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ i : ℤ, Projective (schemeModuleStalk (K.X i) x)]
    (v : schemeModuleStalk N x ≃ₗ[S] S)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) (n : ℕ) :
    Ext (schemeModuleStalk A x) (ModuleCat.of S S) n ≃ₗ[S]
      schemeModuleStalk ((schemeModuleReflectedInternalHom K N).homology n) x := by
  let Kₓ := (F₁).obj K
  let L := schemeModuleReflectedInternalHom K N
  let _ (i : ℤ) : Projective (Kₓ.X i) := inferInstanceAs (Projective (schemeModuleStalk (K.X i) x))
  let eₓ : Kₓ.homology 0 ≅ schemeModuleStalk A x := (K.sc 0).mapHomologyIso (F) ≪≫ (F).mapIso e
  exact (extLinearEquivOfBoundedReflectedDual Kₓ d (schemeModuleStalk A x) n eₓ).trans
    ((homologyMapIso (schemeModuleStalkReflectedDualIso x K N v hEval).symm n).toLinearEquiv.trans
      ((L.sc n).mapHomologyIso (F)).toLinearEquiv)

end QtSelection.Geometry.Canonical
