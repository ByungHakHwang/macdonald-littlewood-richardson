import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualSections
import QtSelection.Geometry.Canonical.ClosedQuotientAmbientDeterminantStalk

/-!
# Native affine data for the closed-immersion top dual comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex
open Opposite RingTheory.Sequence KaehlerDifferential
open QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

section Frame

variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] {n : ℕ}

/-- A determinant frame remains a frame after extending its scalar ring. -/
def extendExteriorFrame (e : (⋀[R]^n M) ≃ₗ[R] R) : (⋀[S]^n (S ⊗[R] M)) ≃ₗ[S] S :=
  (exteriorPowerBaseChange R S M n).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e).trans
      (TensorProduct.AlgebraTensorModule.rid R S S))

/-- The extended frame vector is the exterior coefficient change of the original frame vector. -/
theorem extendExteriorFrame_symm_one (e : (⋀[R]^n M) ≃ₗ[R] R) :
    (extendExteriorFrame (S := S) e).symm 1 =
      exteriorCoefficientMap (A := S) n (TensorProduct.mk R S M 1) (e.symm 1) :=
  (show (extendExteriorFrame (S := S) e).symm 1 =
    exteriorPowerBaseChange R S M n ((1 : S) ⊗ₜ[R] e.symm 1) from rfl).trans
    (exteriorCoefficientMap_includeTensor (R := R) (A := S) (M := M) n (e.symm 1)).symm

end Frame

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) (M : X.Modules) (U : Y.Opens) (k s : ℕ)

local notation "V" => i ⁻¹ᵁ U
local notation "SecRing" => Γ(Y, U)
local notation "QuotRing" => Γ(X, i ⁻¹ᵁ U)
local notation "J" => RingHom.ker (i.app U).hom
local notation "ambient" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "source" => relativeExteriorCotangentSheaf κ (i ≫ f) s
local notation "Push" => Scheme.Modules.pushforward i
local notation "G" => schemeModuleSectionsOnOpen U
local notation "G₁" => Functor.mapHomologicalComplex (G) (ComplexShape.up ℤ)
local notation "α" => ((affineBaseSections κ f).app (op U)).hom.toAlgebra
local notation "β" => ((affineBaseSections κ (i ≫ f)).app (op V)).hom.toAlgebra

local instance closedAffineTopDataQuotientAlgebra : Algebra SecRing QuotRing := (i.app U).hom.toAlgebra

/-- Data on one affine neighborhood for the determinant comparison. -/
structure ClosedImmersionAffineTopDualData where
  affine : IsAffineOpen U
  equations : Fin (k + 1) → SecRing
  equations_generate : Ideal.ofList (List.ofFn equations) = J
  equations_regular : IsWeaklyRegular SecRing (List.ofFn equations)
  ambientSmooth : letI : Algebra κ SecRing := α; Algebra.FormallySmooth κ SecRing
  sourceSmooth : letI : Algebra κ QuotRing := β; Algebra.FormallySmooth κ QuotRing
  index : Type u
  indexFintype : Fintype index
  moduleBasis : Module.Basis index QuotRing Γ(M, V)
  cotangentBasis : letI : Algebra κ QuotRing := β; Module.Basis (Fin s) QuotRing Ω[QuotRing⁄κ]
  frame : Γ(ambient, U) ≃ₗ[SecRing] SecRing

variable {κ i f M U k s}
  (a : ClosedImmersionAffineTopDualData κ i f M U k s)

/-- The affine volume frame with coefficients in the source section ring. -/
def ClosedImmersionAffineTopDualData.quotientFrame :
    letI : Algebra κ SecRing := α
    (⋀[QuotRing]^(k + 1 + s) (QuotRing ⊗[SecRing] Ω[SecRing⁄κ])) ≃ₗ[QuotRing] QuotRing := by
  let _ : Algebra κ SecRing := α
  exact extendExteriorFrame (S := QuotRing) ((relativeExteriorCotangentSectionsEquiv κ f (k + 1 + s) a.affine).trans a.frame)

omit [IsClosedImmersion i] in
/-- The normalized affine volume in quotient coefficients is the coefficient
change of the underlying frame section. -/
theorem ClosedImmersionAffineTopDualData.quotientFrame_symm_one :
    letI : Algebra κ SecRing := α
    a.quotientFrame.symm 1 = exteriorCoefficientMap (A := QuotRing) (k + 1 + s)
      (TensorProduct.mk SecRing QuotRing Ω[SecRing⁄κ] 1)
      ((relativeExteriorCotangentSectionsEquiv κ f (k + 1 + s) a.affine).symm (a.frame.symm 1)) := by
  let _ : Algebra κ SecRing := α
  exact extendExteriorFrame_symm_one (S := QuotRing)
    ((relativeExteriorCotangentSectionsEquiv κ f (k + 1 + s) a.affine).trans a.frame)

/-- The split cotangent sequence attached to a regular affine neighborhood. -/
def ClosedImmersionAffineTopDualData.split :
    letI : Algebra κ SecRing := α
    letI : Algebra κ QuotRing := β
    QuotRing ⊗[SecRing] Ω[SecRing⁄κ] ≃ₗ[QuotRing] (QuotRing ⊗[SecRing] J) × Ω[QuotRing⁄κ] := by
  let _ : Algebra κ SecRing := α
  let _ : Algebra κ QuotRing := β
  let _ : IsScalarTower κ SecRing QuotRing := affineSectionCotangent_isScalarTower κ i f U
  let _ : Algebra.FormallySmooth κ SecRing := a.ambientSmooth
  let _ : Algebra.FormallySmooth κ QuotRing := a.sourceSmooth
  exact conormalCotangentSplit κ SecRing QuotRing (i.app_surjective U a.affine)

/-- The top dual map on native affine sections determined by the closed
immersion data and a bounded locally projective resolution. -/
def ClosedImmersionAffineTopDualData.sectionsEquiv [M.IsQuasicoherent]
    (K : CochainComplex Y.Modules ℤ) (d : ℤ) (e : K.homology 0 ≅ (Push).obj M)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [∀ j : ℤ, Projective (((G₁).obj K).X j)]
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hD : ∀ j : ℤ, ((schemeModuleReflectedInternalHom K (ambient)).X j).IsQuasicoherent) :
    Γ((schemeModuleReflectedInternalHom K (ambient)).homology ((k + 1 : ℕ) : ℤ), U) ≃ₗ[SecRing]
      Γ((Push).obj (schemeModuleInternalHom M (source)), U) := by
  let _ : Fintype a.index := a.indexFintype
  exact closedImmersionAffineTopDualSectionsEquiv κ i f a.affine M (ambient) K d e hK hD
    a.equations a.equations_generate a.equations_regular a.moduleBasis a.frame
      a.quotientFrame a.cotangentBasis a.split

end QtSelection.Geometry.Canonical
