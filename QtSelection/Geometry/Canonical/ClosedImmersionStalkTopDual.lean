import QtSelection.Geometry.Canonical.SchemeModuleStalkTopExtFrame
import QtSelection.Geometry.Canonical.ClosedImmersionModuleStalk
import QtSelection.Geometry.Canonical.RelativeExteriorCotangentStalk

/-!
# The intrinsic top dual comparison on a closed immersion's stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex
open RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "x" => i y
local notation "Rstalk" => Y.presheaf.stalk (i y)
local notation "Bstalk" => X.presheaf.stalk y
local notation "I" => RingHom.ker (i.stalkMap y).hom
local notation "Xpush" => Scheme.Modules.pushforward i
local notation "F" => schemeModuleStalkFunctor Y x
local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)
local notation "α" => affineBaseStalkAlgebra κ f x
local notation "β" => affineBaseStalkAlgebra κ (i ≫ f) y
set_option hygiene true

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) (y : X)

local instance closedImmersionStalkTopDualQuotientAlgebra : Algebra Rstalk Bstalk := (i.stalkMap y).hom.toAlgebra

/-- The stalk of the closed direct image of determinant-valued internal Hom
is the quotient-linear Hom valued in that determinant. -/
def closedImmersionStalkTopDualTargetEquiv (M : X.Modules) (s : ℕ)
    (hEval : Function.Bijective (schemeModuleInternalHomStalkEval M
      (relativeExteriorCotangentSheaf κ (i ≫ f) s) y)) :
    letI : Algebra κ Bstalk := β
    letI : Module Rstalk (schemeModuleStalk M y) := Module.compHom _ (i.stalkMap y).hom
    letI : IsScalarTower Rstalk Bstalk (schemeModuleStalk M y) := IsScalarTower.of_compHom _ _ _
    (eω : schemeModuleStalk (relativeExteriorCotangentSheaf κ (i ≫ f) s) y
      ≃ₗ[Bstalk] ⋀[Bstalk]^s (KaehlerDifferential κ Bstalk)) →
    schemeModuleStalk ((Xpush).obj (schemeModuleInternalHom M
      (relativeExteriorCotangentSheaf κ (i ≫ f) s))) x ≃ₗ[Rstalk]
      affineCotangentHomModule (R := Rstalk) (S := Bstalk) (E := schemeModuleStalk M y)
        (Q := KaehlerDifferential κ Bstalk) (s := s) := by
  let _ : Algebra κ Bstalk := β
  let _ : Module Rstalk (schemeModuleStalk M y) := Module.compHom _ (i.stalkMap y).hom
  let _ : IsScalarTower Rstalk Bstalk (schemeModuleStalk M y) := IsScalarTower.of_compHom _ _ _
  intro eω
  let W := relativeExteriorCotangentSheaf κ (i ≫ f) s
  let H := schemeModuleInternalHom M W
  let L := ⋀[Bstalk]^s (KaehlerDifferential κ Bstalk)
  let _ : Module Rstalk (schemeModuleStalk H y) := Module.compHom _ (i.stalkMap y).hom
  let _ : IsScalarTower Rstalk Bstalk (schemeModuleStalk H y) := IsScalarTower.of_compHom _ _ _
  let _ : Module Rstalk L := Module.compHom _ (i.stalkMap y).hom
  let _ : IsScalarTower Rstalk Bstalk L := IsScalarTower.of_compHom _ _ _
  let t := LinearEquiv.ofBijective (schemeModuleInternalHomStalkEval M W y) hEval
  let j := (closedImmersionModulePushforwardStalkIso i H y).toLinearEquiv
  exact j.trans ((t.trans (LinearEquiv.congrRight eω)).restrictScalars Rstalk)

/-- The actual stalk top dual map from the bounded projective resolution
to the closed quotient's determinant-valued internal Hom. -/
def closedImmersionStalkTopDualEquiv
    (M : X.Modules) (N : Y.Modules) (K : CochainComplex Y.Modules ℤ) (d : ℤ)
    (e₀ : K.homology 0 ≅ (Xpush).obj M)
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ z : ℤ, Projective (schemeModuleStalk (K.X z) x)]
    {k s : ℕ} {ι : Type u} [Fintype ι]
    (a : Fin (k + 1) → Rstalk) (hGen : Ideal.ofList (List.ofFn a) = I)
    (hReg : IsWeaklyRegular Rstalk (List.ofFn a)) (b : Module.Basis ι Bstalk (schemeModuleStalk M y))
    (v : schemeModuleStalk N x ≃ₗ[Rstalk] Rstalk)
    (hEval : ∀ z : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X z) N x))
    (hTarget : Function.Bijective (schemeModuleInternalHomStalkEval M
      (relativeExteriorCotangentSheaf κ (i ≫ f) s) y)) :
    letI : Algebra κ Rstalk := α
    letI : Algebra κ Bstalk := β
    (w : (⋀[Bstalk]^(k + 1 + s) (Bstalk ⊗[Rstalk] (KaehlerDifferential κ Rstalk))) ≃ₗ[Bstalk] Bstalk) →
    (c : Module.Basis (Fin s) Bstalk (KaehlerDifferential κ Bstalk)) →
    (e : (Bstalk ⊗[Rstalk] (KaehlerDifferential κ Rstalk)) ≃ₗ[Bstalk]
      (Bstalk ⊗[Rstalk] I) × (KaehlerDifferential κ Bstalk)) →
    (eω : schemeModuleStalk (relativeExteriorCotangentSheaf κ (i ≫ f) s) y
      ≃ₗ[Bstalk] ⋀[Bstalk]^s (KaehlerDifferential κ Bstalk)) →
    schemeModuleStalk ((schemeModuleReflectedInternalHom K N).homology ((k + 1 : ℕ) : ℤ)) x ≃ₗ[Rstalk]
      schemeModuleStalk ((Xpush).obj (schemeModuleInternalHom M
        (relativeExteriorCotangentSheaf κ (i ≫ f) s))) x := by
  let _ : Algebra κ Rstalk := α
  let _ : Algebra κ Bstalk := β
  let _ : Module Rstalk (schemeModuleStalk M y) := Module.compHom _ (i.stalkMap y).hom
  let _ : IsScalarTower Rstalk Bstalk (schemeModuleStalk M y) := IsScalarTower.of_compHom _ _ _
  intro w c e eω
  let P := (Xpush).obj M
  let EF := (linearExtFunctor Rstalk (ModuleCat.{u} Rstalk) (k + 1)).flip.obj (ModuleCat.of Rstalk Rstalk)
  let q := closedImmersionModulePushforwardStalkIso i M y
  let u := schemeModuleNativeStalkExtFromResolutionEquiv (X := Y) x K P N d e₀ v hEval (k + 1)
  let v := (EF.mapIso q.symm.op).toLinearEquiv
  let eCot := extFiniteFreeRegularCotangentEquiv a hGen (i.stalkMap_surjective y) hReg b w c e
  let eTarget := closedImmersionStalkTopDualTargetEquiv κ i f y M s hTarget eω
  exact u.symm.trans (v.trans (eCot.trans eTarget.symm))

end QtSelection.Geometry.Canonical
