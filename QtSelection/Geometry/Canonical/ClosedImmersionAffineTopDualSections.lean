import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenExtStalk
import QtSelection.Geometry.Canonical.AffineClosedImmersionCotangentAdjunction
import QtSelection.Geometry.Canonical.AffineTopExtCotangent

/-!
# Native affine section coordinates of the top dual comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex
open Opposite RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "V" => i ⁻¹ᵁ U
local notation "SecRing" => Γ(Y, U)
local notation "QuotRing" => Γ(X, i ⁻¹ᵁ U)
local notation "J" => RingHom.ker (i.app U).hom
local notation "G" => schemeModuleSectionsOnOpen U
local notation "G₁" => Functor.mapHomologicalComplex (G) (ComplexShape.up ℤ)
local notation "Push" => Scheme.Modules.pushforward i
local notation "α" => ((affineBaseSections κ f).app (op U)).hom.toAlgebra
local notation "β" => ((affineBaseSections κ (i ≫ f)).app (op V)).hom.toAlgebra
set_option hygiene true

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) {U : Y.Opens} (hU : IsAffineOpen U)

local instance closedImmersionAffineTopDualSectionsAlgebra : Algebra SecRing QuotRing := (i.app U).hom.toAlgebra

/-- On the affine source open, the actual determinant-valued internal Hom
is the corresponding linear Hom of its section modules. -/
def closedImmersionAffineTopDualTargetSectionsEquiv (M : X.Modules) [M.IsQuasicoherent] (s : ℕ) :
    letI : Algebra κ QuotRing := β
    letI : Module SecRing Γ(M, V) := Module.compHom _ (i.app U).hom
    letI : IsScalarTower SecRing QuotRing Γ(M, V) := IsScalarTower.of_compHom _ _ _
    Γ((Push).obj (schemeModuleInternalHom M (relativeExteriorCotangentSheaf κ (i ≫ f) s)), U)
      ≃ₗ[SecRing] affineCotangentHomModule (R := SecRing) (S := QuotRing) (E := Γ(M, V))
        (Q := KaehlerDifferential κ QuotRing) (s := s) := by
  let _ : Algebra κ QuotRing := β
  let _ : Module SecRing Γ(M, V) := Module.compHom _ (i.app U).hom
  let _ : IsScalarTower SecRing QuotRing Γ(M, V) := IsScalarTower.of_compHom _ _ _
  let E := Γ(M, V)
  let W := relativeExteriorCotangentSheaf κ (i ≫ f) s
  let L := ⋀[QuotRing]^s (KaehlerDifferential κ QuotRing)
  let H := schemeModuleInternalHom M W
  let _ : Module SecRing Γ(H, V) := Module.compHom _ (i.app U).hom
  let _ : IsScalarTower SecRing QuotRing Γ(H, V) := IsScalarTower.of_compHom _ _ _
  let _ : Module SecRing L := Module.compHom _ (i.app U).hom
  let _ : IsScalarTower SecRing QuotRing L := IsScalarTower.of_compHom _ _ _
  let hom := schemeModuleAffineInternalHomSectionsEquiv M W (hU.preimage i)
  let det := relativeExteriorCotangentSectionsEquiv κ (i ≫ f) s (hU.preimage i)
  let d : Γ(H, V) ≃ₗ[QuotRing] (E →ₗ[QuotRing] L) := hom.trans (LinearEquiv.congrRight det.symm)
  exact d.restrictScalars SecRing

/-- The native section map from top cohomology of the dual resolution to
the cotangent determinant-valued direct image on an affine regular chart. -/
def closedImmersionAffineTopDualSectionsEquiv
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
    (K : CochainComplex Y.Modules ℤ) (d : ℤ) (e₀ : K.homology 0 ≅ (Push).obj M)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [∀ z : ℤ, Projective (((G₁).obj K).X z)]
    (hK : ∀ z : ℤ, (K.X z).IsQuasicoherent)
    (hD : ∀ z : ℤ, ((schemeModuleReflectedInternalHom K N).X z).IsQuasicoherent)
    {k s : ℕ} {ι : Type u} [Fintype ι]
    (a : Fin (k + 1) → SecRing) (hGen : Ideal.ofList (List.ofFn a) = J)
    (hReg : IsWeaklyRegular SecRing (List.ofFn a)) (b : Module.Basis ι QuotRing Γ(M, V))
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing) :
    letI : Algebra κ SecRing := α
    letI : Algebra κ QuotRing := β
    (w : (⋀[QuotRing]^(k + 1 + s) (QuotRing ⊗[SecRing] (KaehlerDifferential κ SecRing))) ≃ₗ[QuotRing] QuotRing) →
    (c : Module.Basis (Fin s) QuotRing (KaehlerDifferential κ QuotRing)) →
    (e : (QuotRing ⊗[SecRing] (KaehlerDifferential κ SecRing)) ≃ₗ[QuotRing]
      (QuotRing ⊗[SecRing] J) × (KaehlerDifferential κ QuotRing)) →
    Γ((schemeModuleReflectedInternalHom K N).homology ((k + 1 : ℕ) : ℤ), U) ≃ₗ[SecRing]
      Γ((Push).obj (schemeModuleInternalHom M (relativeExteriorCotangentSheaf κ (i ≫ f) s)), U) := by
  let _ : Algebra κ SecRing := α
  let _ : Algebra κ QuotRing := β
  let _ : Module SecRing Γ(M, V) := Module.compHom _ (i.app U).hom
  let _ : IsScalarTower SecRing QuotRing Γ(M, V) := IsScalarTower.of_compHom _ _ _
  intro w c e
  let eExt := schemeModuleAffineOpenExtEquiv hU K ((Push).obj M) N d e₀ hK hD v (k + 1)
  let eCot := extFiniteFreeRegularCotangentEquiv a hGen (i.app_surjective U hU) hReg b w c e
  let eTarget := closedImmersionAffineTopDualTargetSectionsEquiv κ i f hU M s
  exact eExt.symm.trans (eCot.trans eTarget.symm)

end QtSelection.Geometry.Canonical
