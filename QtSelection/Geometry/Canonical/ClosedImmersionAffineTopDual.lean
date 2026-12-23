import QtSelection.Geometry.Canonical.AffineClosedImmersionCotangentAdjunction
import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforwardNaturality
import QtSelection.Geometry.Canonical.SchemeModuleAffineRegularExtPushforward
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomStalkTransport
import QtSelection.Geometry.Canonical.SchemeModuleReflectedInternalHomRestriction

/-!
# Top dual cohomology on an affine neighborhood of a closed immersion
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex HomologicalComplex RingTheory.Sequence Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "V" => i ⁻¹ᵁ U
local notation "R" => Γ(Y, U)
local notation "S" => Γ(X, i ⁻¹ᵁ U)
local notation "j" => hU.fromSpec
local notation "J" => RingHom.ker (i.app U).hom
local notation "F" => Scheme.Modules.restrictFunctor j
local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)
local notation "G" => @moduleSpecΓFunctor Γ(Y, U)
local notation "Push" => Scheme.Modules.pushforward i
local notation "α" => ((affineBaseSections κ f).app (op U)).hom.toAlgebra
local notation "β" => ((affineBaseSections κ (i ≫ f)).app (op V)).hom.toAlgebra
set_option hygiene true

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (f : Y ⟶ Spec (CommRingCat.of κ)) {U : Y.Opens} (hU : IsAffineOpen U)

local instance closedImmersionAffineTopDualQuotientAlgebra : Algebra R S := (i.app U).hom.toAlgebra

set_option maxHeartbeats 1600000 in
/-- On the source affine open, internal Hom with values in the native
cotangent determinant is the associated module of the corresponding affine functionals. -/
def closedImmersionAffineCotangentHomRestrictIso (M : X.Modules) [M.IsQuasicoherent]
    {s : ℕ} [Wqc : (relativeExteriorCotangentSheaf κ (i ≫ f) s).IsQuasicoherent] :
    letI : Algebra κ S := β
    (schemeModuleInternalHom M (relativeExteriorCotangentSheaf κ (i ≫ f) s)).restrict (hU.preimage i).fromSpec ≅
      schemeModuleInternalHom (tilde (ModuleCat.of S Γ(M, V)))
        (tilde (ModuleCat.of S (⋀[S]^s (KaehlerDifferential κ S)))) := by
  let _ : Algebra κ S := β
  let hV := hU.preimage i
  let W := relativeExteriorCotangentSheaf κ (i ≫ f) s
  let eM := quasicoherentRestrictFromSpecIsoTildeSections M hV
  let eW : W.restrict hV.fromSpec ≅ tilde (ModuleCat.of S (⋀[S]^s (KaehlerDifferential κ S))) :=
    quasicoherentRestrictFromSpecIsoTildeSections W hV ≪≫ (tilde.functor S).mapIso
      (relativeExteriorCotangentSectionsEquiv κ (i ≫ f) s hV).symm.toModuleIso
  exact schemeModuleInternalHomRestrictIso hV.fromSpec M W ≪≫
    (schemeModuleInternalHomTargetFunctor (M.restrict hV.fromSpec)).mapIso eW ≪≫
    (schemeModuleInternalHomSourceIso eM (tilde (ModuleCat.of S (⋀[S]^s (KaehlerDifferential κ S))))).symm

set_option maxHeartbeats 2300000 in
/-- A finite-free regular-quotient chart identifies the actual restricted
top cohomology of the dual complex with the restricted determinant-valued direct image. -/
def closedImmersionAffineTopDualIso
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
    (K : CochainComplex Y.Modules ℤ) (d : ℤ)
    (p : K ⟶ (singleFunctor Y.Modules 0).obj ((Push).obj M)) [QuasiIso p]
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [∀ z : ℤ, Projective ((G).obj (((F₁).obj K).X z))]
    (hK : ∀ z : ℤ, (((F₁).obj K).X z).IsQuasicoherent)
    (hD : ∀ z : ℤ, ((schemeModuleReflectedInternalHom ((F₁).obj K) (N.restrict j)).X z).IsQuasicoherent)
    {k s : ℕ} {ι : Type u} [Fintype ι]
    [Wqc : (relativeExteriorCotangentSheaf κ (i ≫ f) s).IsQuasicoherent]
    (a : Fin (k + 1) → R) (hGen : Ideal.ofList (List.ofFn a) = J)
    (hReg : IsWeaklyRegular R (List.ofFn a)) (b : Module.Basis ι S Γ(M, V))
    (v : (G).obj (N.restrict j) ≃ₗ[R] R) :
    letI : Algebra κ R := α
    letI : Algebra κ S := β
    (w : (⋀[S]^(k + 1 + s) (S ⊗[R] (KaehlerDifferential κ R))) ≃ₗ[S] S) →
    (c : Module.Basis (Fin s) S (KaehlerDifferential κ S)) →
    (e : (S ⊗[R] (KaehlerDifferential κ R)) ≃ₗ[S]
      (S ⊗[R] J) × (KaehlerDifferential κ S)) →
    ((schemeModuleReflectedInternalHom K N).homology ((k + 1 : ℕ) : ℤ)).restrict j ≅
      ((Push).obj (schemeModuleInternalHom M (relativeExteriorCotangentSheaf κ (i ≫ f) s))).restrict j := by
  let _ : Algebra κ R := α
  let _ : Algebra κ S := β
  intro w c e
  let W := relativeExteriorCotangentSheaf κ (i ≫ f) s
  let P := Scheme.Modules.pushforward (Spec.map (i.app U))
  let A := ((Push).obj M).restrict j
  let C := (F₁).obj K
  let p₀ : C ⟶ (singleFunctor (Spec R).Modules 0).obj A :=
    (F₁).map p ≫ ((F).mapCochainComplexSingleFunctor 0).hom.app ((Push).obj M)
  let _ : QuasiIso p₀ := inferInstance
  let _ : Module R Γ(M, V) := Module.compHom _ (i.app U).hom
  let _ : IsScalarTower R S Γ(M, V) := IsScalarTower.of_compHom R S _
  let _ : SMulCommClass S R Γ(M, V) := ⟨fun s r m ↦ by
    change s • (algebraMap R S r • m) = algebraMap R S r • (s • m)
    rw [smul_smul, smul_smul, mul_comm]⟩
  let eA : (G).obj A ≃ₗ[R] Γ(M, V) := (closedImmersionAffinePushforwardSectionsIso i hU M).toLinearEquiv
  let e₁ := schemeModuleReflectedInternalHomRestrictHomologyIso j K N ((k + 1 : ℕ) : ℤ)
  let e₂ := schemeModuleAffineTopExtPushforwardIso R a hGen (i.app_surjective U hU) hReg b
    C A (N.restrict j) d p₀ hK hD eA v w c e
  let e₃ := closedImmersionAffinePushforwardRestrictIso i hU (schemeModuleInternalHom M W) ≪≫
    P.mapIso (closedImmersionAffineCotangentHomRestrictIso κ i f hU M (s := s))
  exact e₁ ≪≫ e₂ ≪≫ e₃.symm

end QtSelection.Geometry.Canonical
