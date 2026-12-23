import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPoint
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenExtStalk

/-!
# Affine Ext at arbitrary points of the ambient scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open CochainComplex HomologicalComplex QtSelection.Geometry.Cohomology
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) [hxU : Fact (x ∈ U)]

local notation "hx" => (Fact.out : x ∈ U)
local notation "SecRing" => Γ(X, U)
local notation "StalkRing" => X.presheaf.stalk x
local instance affineOpenPointExtAlgebra : Algebra SecRing StalkRing := schemeModuleOpenPointStalkAlgebra x hx
local notation "E" => ModuleCat.extendScalars (algebraMap SecRing StalkRing)
local notation "G" => schemeModuleSectionsOnOpen U
local notation "F" => schemeModuleStalkFunctor X x
local notation "c" => ComplexShape.up ℤ
local notation "G₁" => Functor.mapHomologicalComplex (G) c
local notation "F₁" => Functor.mapHomologicalComplex (F) c

include hU in
/-- On every affine open the actual stalk is a flat extension of its section ring. -/
theorem schemeModuleAffineOpenPointFlat : Module.Flat SecRing StalkRing := by
  let p := hU.primeIdealOf ⟨x, hx⟩
  let _ : IsLocalization p.asIdeal.primeCompl StalkRing := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.flat StalkRing p.asIdeal.primeCompl

/-- The normalized affine-open Ext comparison commutes with the actual
germ at an arbitrary point of its ambient scheme. -/
theorem schemeModuleAffineOpenExtEquiv_point
    (K : CochainComplex X.Modules ℤ) (A N : X.Modules) [A.IsQuasicoherent] [N.IsQuasicoherent]
    (d : ℤ) (e : K.homology 0 ≅ A)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ i : ℤ, Module.Finite SecRing (((G₁).obj K).X i)]
    [∀ i : ℤ, Module.Projective SecRing (((G₁).obj K).X i)]
    [∀ i : ℤ, Projective (((G₁).obj K).X i)] [∀ i : ℤ, Projective (schemeModuleStalk (K.X i) x)]
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent)
    (hL : ∀ i : ℤ, ((schemeModuleReflectedInternalHom K N).X i).IsQuasicoherent)
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x)) (n : ℕ) :
    let _ : Module.Flat SecRing StalkRing := schemeModuleAffineOpenPointFlat hU x
    let L := schemeModuleReflectedInternalHom K N
    let _ : (L.homology n).IsQuasicoherent := schemeComplexHomology_isQuasicoherent L n hL
    (E).map (schemeModuleAffineOpenExtEquiv hU K A N d e hK hL v n).toModuleIso.hom ≫
        (schemeModuleAffineOpenPointStalkIso x (L.homology n) hU).hom =
      (extDualFlatBaseChangeIso SecRing StalkRing ((G₁).obj K) d ((G).obj A) n
        (schemeModuleAffineOpenResolutionIso hU K A hK e)).hom ≫
        ((linearExtFunctor StalkRing (ModuleCat.{u} StalkRing) n).flip.obj (ModuleCat.of StalkRing StalkRing)).map
          (schemeModuleAffineOpenPointStalkIso x A hU).inv.op ≫
        (schemeModuleNativeStalkExtFromResolutionEquiv (X := X) x K A N d e
          (schemeModuleAffineOpenPointFrame x N hU v) hEval n).toModuleIso.hom := by
  let _ : Module.Flat SecRing StalkRing := schemeModuleAffineOpenPointFlat hU x
  let y := hU.primeIdealOf ⟨x, hx⟩
  have h : hU.fromSpec y = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  clear_value y
  subst x
  dsimp only
  rw [schemeModuleAffineOpenPointStalkIso_fromSpec, schemeModuleAffineOpenPointStalkIso_fromSpec,
    schemeModuleAffineOpenPointFrame_fromSpec]
  exact schemeModuleAffineOpenExtEquiv_stalk hU y K A N d e hK hL v hEval n

end QtSelection.Geometry.Canonical
