import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualData
import QtSelection.Geometry.Canonical.ClosedImmersionStalkTopDualIndependence

/-!
# Normalized data for the intrinsic closed-immersion top dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex
open RingTheory.Sequence KaehlerDifferential
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "x" => i y
local notation "Rstalk" => Y.presheaf.stalk (i y)
local notation "Bstalk" => X.presheaf.stalk y
local notation "I" => RingHom.ker (i.stalkMap y).hom
local notation "Push" => Scheme.Modules.pushforward i
local notation "F" => schemeModuleStalkFunctor Y x
local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)
local notation "α" => affineBaseStalkAlgebra κ f x
local notation "β" => affineBaseStalkAlgebra κ (i ≫ f) y
local notation "ambient" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "source" => relativeExteriorCotangentSheaf κ (i ≫ f) s
set_option hygiene true

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) (M : X.Modules) (y : X) (k s : ℕ)

local instance stalkTopDualDataQuotientAlgebra : Algebra Rstalk Bstalk := (i.stalkMap y).hom.toAlgebra

/-- Choices of equations, bases, and a compatible ambient frame at a
point of the closed immersion. -/
structure ClosedImmersionStalkTopDualData where
  equations : Fin (k + 1) → Rstalk
  equations_generate : Ideal.ofList (List.ofFn equations) = I
  equations_regular : IsWeaklyRegular Rstalk (List.ofFn equations)
  ambientSmooth : letI : Algebra κ Rstalk := α; Algebra.FormallySmooth κ Rstalk
  sourceSmooth : letI : Algebra κ Bstalk := β; Algebra.FormallySmooth κ Bstalk
  index : Type u
  indexFintype : Fintype index
  moduleBasis : Module.Basis index Bstalk (schemeModuleStalk M y)
  cotangentBasis : letI : Algebra κ Bstalk := β; Module.Basis (Fin s) Bstalk Ω[Bstalk⁄κ]
  frame : schemeModuleStalk (ambient) x ≃ₗ[Rstalk] Rstalk

variable {κ i f M y k s} (a : ClosedImmersionStalkTopDualData κ i f M y k s)

/-- The intrinsic stalk frame with coefficients in the quotient stalk ring. -/
def ClosedImmersionStalkTopDualData.quotientFrame :
    letI : Algebra κ Rstalk := α
    (⋀[Bstalk]^(k + 1 + s) (Bstalk ⊗[Rstalk] Ω[Rstalk⁄κ])) ≃ₗ[Bstalk] Bstalk := by
  let _ : Algebra κ Rstalk := α
  exact extendExteriorFrame (S := Bstalk) ((relativeExteriorCotangentStalkEquiv κ f (k + 1 + s) x).symm.trans a.frame)

omit [IsClosedImmersion i] in
/-- The actual ambient determinant coefficient map defines the same
unit vector as the quotient frame. -/
theorem ClosedImmersionStalkTopDualData.quotientFrame_symm_one :
    letI : Algebra κ Rstalk := α
    a.quotientFrame.symm 1 = closedQuotientAmbientDeterminantStalkMap κ i f y (k + 1 + s) (a.frame.symm 1) := by
  let _ : Algebra κ Rstalk := α
  exact extendExteriorFrame_symm_one (S := Bstalk)
    ((relativeExteriorCotangentStalkEquiv κ f (k + 1 + s) x).symm.trans a.frame)

omit [IsClosedImmersion i] in
/-- The native scalar tower from the ground ring through the ambient stalk. -/
theorem closedImmersionStalkCotangentScalarTower :
    letI : Algebra κ Rstalk := α
    letI : Algebra κ Bstalk := β
    IsScalarTower κ Rstalk Bstalk := by
  let _ : Algebra κ Rstalk := α
  let _ : Algebra κ Bstalk := β
  exact IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (affineBaseStalkRingHom_comp_stalkMap κ f i y)).symm

/-- The exact sequence at the quotient stalk with its chosen splitting. -/
def ClosedImmersionStalkTopDualData.split :
    letI : Algebra κ Rstalk := α
    letI : Algebra κ Bstalk := β
    Bstalk ⊗[Rstalk] Ω[Rstalk⁄κ] ≃ₗ[Bstalk] (Bstalk ⊗[Rstalk] I) × Ω[Bstalk⁄κ] := by
  let _ : Algebra κ Rstalk := α
  let _ : Algebra κ Bstalk := β
  let _ : IsScalarTower κ Rstalk Bstalk := closedImmersionStalkCotangentScalarTower (κ := κ) (i := i) (f := f) (y := y)
  let _ : Algebra.FormallySmooth κ Rstalk := a.ambientSmooth
  let _ : Algebra.FormallySmooth κ Bstalk := a.sourceSmooth
  exact conormalCotangentSplit κ Rstalk Bstalk (i.stalkMap_surjective y)

/-- The top cohomology comparison at the native stalk with the chosen data. -/
def ClosedImmersionStalkTopDualData.stalkEquiv (K : CochainComplex Y.Modules ℤ) (d : ℤ)
    (e : K.homology 0 ≅ (Push).obj M)
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ j : ℤ, Projective (schemeModuleStalk (K.X j) x)]
    (hEval : ∀ j : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X j) (ambient) x))
    (hTarget : Function.Bijective (schemeModuleInternalHomStalkEval M (source) y)) :
    schemeModuleStalk ((schemeModuleReflectedInternalHom K (ambient)).homology ((k + 1 : ℕ) : ℤ)) x ≃ₗ[Rstalk]
      schemeModuleStalk ((Push).obj (schemeModuleInternalHom M (source))) x := by
  let _ : Fintype a.index := a.indexFintype
  exact closedImmersionStalkTopDualEquiv κ i f y M (ambient) K d e a.equations a.equations_generate
    a.equations_regular a.moduleBasis a.frame hEval hTarget a.quotientFrame a.cotangentBasis a.split
      (relativeExteriorCotangentStalkEquiv κ (i ≫ f) s y)

/-- All choices of compatible native top dual data give the same map at a point. -/
theorem ClosedImmersionStalkTopDualData.stalkEquiv_eq
    (b : ClosedImmersionStalkTopDualData κ i f M y k s)
    (K : CochainComplex Y.Modules ℤ) (d : ℤ) (e : K.homology 0 ≅ (Push).obj M)
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ j : ℤ, Projective (schemeModuleStalk (K.X j) x)]
    (hEval : ∀ j : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X j) (ambient) x))
    (hTarget : Function.Bijective (schemeModuleInternalHomStalkEval M (source) y)) :
    a.stalkEquiv K d e hEval hTarget = b.stalkEquiv K d e hEval hTarget := by
  let _ : Algebra κ Rstalk := α
  let _ : Algebra κ Bstalk := β
  let _ : Fintype a.index := a.indexFintype
  let _ : Fintype b.index := b.indexFintype
  exact closedImmersionStalkTopDualEquiv_independent κ i f y M (ambient) K d e
    a.equations b.equations a.equations_generate b.equations_generate a.equations_regular b.equations_regular
    a.moduleBasis b.moduleBasis a.frame b.frame hEval hTarget a.quotientFrame b.quotientFrame
    a.cotangentBasis b.cotangentBasis a.split b.split (relativeExteriorCotangentStalkEquiv κ (i ≫ f) s y)
    (closedQuotientAmbientDeterminantStalkMap κ i f y (k + 1 + s)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    a.quotientFrame_symm_one.symm b.quotientFrame_symm_one.symm

end QtSelection.Geometry.Canonical
