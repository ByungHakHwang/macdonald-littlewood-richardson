import QtSelection.Geometry.Canonical.ExtFlatBaseChangePairedComplexes
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenDualStalk

/-!
# Ext on affine opens and literal ambient stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open HomologicalComplex CochainComplex QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "c" => ComplexShape.up ℤ

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

local notation "SecRing" => Γ(X, U)
local notation "G" => schemeModuleSectionsOnOpen U
local notation "G₁" => Functor.mapHomologicalComplex (G) c

/-- The degree-zero resolution isomorphism on native affine sections. -/
def schemeModuleAffineOpenResolutionIso (K : CochainComplex X.Modules ℤ) (A : X.Modules)
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent) (e : K.homology 0 ≅ A) :
    ((G₁).obj K).homology 0 ≅ (G).obj A :=
  schemeModuleAffineOpenSectionsHomologyIso hU K 0 hK ≪≫ (G).mapIso e

/-- With a frame and projective affine section terms, the cohomology of
the actual affine dual computes Ext over the affine section ring. -/
def schemeModuleAffineOpenExtEquiv
    (K : CochainComplex X.Modules ℤ) (A N : X.Modules) (d : ℤ) (e : K.homology 0 ≅ A)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [∀ i : ℤ, Projective (((G₁).obj K).X i)]
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent)
    (hL : ∀ i : ℤ, ((schemeModuleReflectedInternalHom K N).X i).IsQuasicoherent)
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing) (n : ℕ) :
    Ext ((G).obj A) (ModuleCat.of SecRing SecRing) n ≃ₗ[SecRing]
      (G).obj ((schemeModuleReflectedInternalHom K N).homology n) :=
  let L := schemeModuleReflectedInternalHom K N
  let δ := schemeModuleAffineOpenReflectedDualIso hU K N hK v
  (extLinearEquivOfBoundedReflectedDual ((G₁).obj K) d ((G).obj A) n
    (schemeModuleAffineOpenResolutionIso hU K A hK e)).trans
      ((homologyMapIso δ.symm n).toLinearEquiv.trans
        (schemeModuleAffineOpenSectionsHomologyIso hU L n hL).toLinearEquiv)

variable (y : PrimeSpectrum Γ(X, U))

local notation "x" => hU.fromSpec y
local notation "StalkRing" => X.presheaf.stalk (hU.fromSpec y)
local instance affineOpenExtStalkAlgebra : Algebra SecRing StalkRing := schemeModuleAffineOpenStalkAlgebra hU y
local notation "E" => ModuleCat.extendScalars (algebraMap SecRing StalkRing)
local notation "F" => schemeModuleStalkFunctor X x
local notation "F₁" => Functor.mapHomologicalComplex (F) c

private instance : Module.Flat SecRing StalkRing := schemeModuleAffineOpenStalkFlat hU y
private instance : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} (algebraMap SecRing StalkRing)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (schemeModuleAffineOpenStalkFlat hU y))

private theorem schemeModuleAffineOpenStalkComplexIso_homologyZero
    (K : CochainComplex X.Modules ℤ) (A : X.Modules) [A.IsQuasicoherent]
    (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent) (e : K.homology 0 ≅ A) :
    homologyMap (schemeModuleAffineOpenStalkComplexIso hU y K hK).hom 0 ≫
        (((K.sc 0).mapHomologyIso (F)) ≪≫ (F).mapIso e).hom =
      (extendedCochainHomologyZeroIso SecRing StalkRing ((G₁).obj K) ((G).obj A)
        (schemeModuleAffineOpenResolutionIso hU K A hK e)).hom ≫
        (schemeModuleAffineOpenStalkIso hU y A).hom := by
  let _ : (K.homology 0).IsQuasicoherent := schemeComplexHomology_isQuasicoherent K 0 hK
  let θ := schemeModuleAffineOpenStalkComparison hU y
  let γ := schemeModuleAffineOpenSectionsHomologyIso hU K 0 hK
  have hc := schemeModuleAffineOpenStalkComplexIso_homology hU y K 0 hK
  have he := θ.naturality e.hom
  simp only [schemeModuleAffineOpenResolutionIso, extendedCochainHomologyZeroIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hc, (E).map_comp]
  exact congrArg (fun z ↦ ((((G₁).obj K).sc 0).mapHomologyIso (E)).hom ≫ (E).map γ.hom ≫ z) he.symm

/-- The actual germ of the affine Ext comparison is the native ambient
stalk comparison after applying flat base change to Ext. -/
theorem schemeModuleAffineOpenExtEquiv_stalk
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
    let L := schemeModuleReflectedInternalHom K N
    let _ : (L.homology n).IsQuasicoherent := schemeComplexHomology_isQuasicoherent L n hL
    (E).map (schemeModuleAffineOpenExtEquiv hU K A N d e hK hL v n).toModuleIso.hom ≫
        (schemeModuleAffineOpenStalkIso hU y (L.homology n)).hom =
      (extDualFlatBaseChangeIso SecRing StalkRing ((G₁).obj K) d ((G).obj A) n
        (schemeModuleAffineOpenResolutionIso hU K A hK e)).hom ≫
        ((linearExtFunctor StalkRing (ModuleCat.{u} StalkRing) n).flip.obj (ModuleCat.of StalkRing StalkRing)).map
          (schemeModuleAffineOpenStalkIso hU y A).inv.op ≫
        (schemeModuleNativeStalkExtFromResolutionEquiv (X := X) x K A N d e
          (schemeModuleAffineOpenStalkFrame hU y N v) hEval n).toModuleIso.hom := by
  let K₀ : CochainComplex (ModuleCat.{u} SecRing) ℤ := (G₁).obj K
  let Kₓ : CochainComplex (ModuleCat.{u} StalkRing) ℤ := (F₁).obj K
  let _ (i : ℤ) : Projective (Kₓ.X i) := inferInstanceAs (Projective (schemeModuleStalk (K.X i) x))
  let L := schemeModuleReflectedInternalHom K N
  let _ : (L.homology n).IsQuasicoherent := schemeComplexHomology_isQuasicoherent L n hL
  let e₀ := schemeModuleAffineOpenResolutionIso hU K A hK e
  let eₓ : Kₓ.homology 0 ≅ schemeModuleStalk A x := (K.sc 0).mapHomologyIso (F) ≪≫ (F).mapIso e
  let a := schemeModuleAffineOpenStalkComplexIso hU y K hK
  let b := schemeModuleAffineOpenStalkComplexIso hU y L hL
  let pR := schemeModuleAffineOpenReflectedDualIso hU K N hK v
  let pS := schemeModuleStalkReflectedDualIso x K N (schemeModuleAffineOpenStalkFrame hU y N v) hEval
  let θ := schemeModuleAffineOpenStalkIso hU y (L.homology n)
  let γ := schemeModuleAffineOpenSectionsHomologyIso hU L n hL
  let κ := (L.sc n).mapHomologyIso (F)
  let μ := (((G₁).obj L).sc n).mapHomologyIso (E)
  let bc := extDualFlatBaseChangeIso SecRing StalkRing K₀ d ((G).obj A) n e₀
  let J := (linearExtFunctor StalkRing (ModuleCat.{u} StalkRing) n).flip.obj (ModuleCat.of StalkRing StalkRing)
  let j := J.map (schemeModuleAffineOpenStalkIso hU y A).inv.op
  let u := (extLinearEquivOfBoundedReflectedDual K₀ d ((G).obj A) n e₀).toModuleIso
  let w := (extLinearEquivOfBoundedReflectedDual Kₓ d (schemeModuleStalk A x) n eₓ).toModuleIso
  let δR := homologyMapIso pR.symm n
  let δS := homologyMapIso pS.symm n
  have h₀ := schemeModuleAffineOpenStalkComplexIso_homologyZero hU y K A hK e
  have hPair := schemeModuleAffineOpenReflectedDualIso_stalk hU y K N hK hL v hEval
  have hp : (E).map u.hom ≫ (E).map δR.hom ≫ μ.inv ≫ homologyMap b.hom n =
      bc.hom ≫ j ≫ w.hom ≫ δS.hom :=
    extDualFlatBaseChangeIso_paired_cohomology SecRing StalkRing K₀ ((G₁).obj L) Kₓ ((F₁).obj L)
      d d ((G).obj A) (schemeModuleStalk A x) e₀ eₓ pR pS a b
      (schemeModuleAffineOpenStalkIso hU y A) h₀ hPair n
  have hc : homologyMap b.hom n ≫ κ.hom = μ.hom ≫ (E).map γ.hom ≫ θ.hom :=
    schemeModuleAffineOpenStalkComplexIso_homology hU y L n hL
  have hc' : μ.inv ≫ homologyMap b.hom n ≫ κ.hom = (E).map γ.hom ≫ θ.hom := by
    rw [hc, μ.inv_hom_id_assoc]
  change (E).map (u.hom ≫ δR.hom ≫ γ.hom) ≫ θ.hom = bc.hom ≫ j ≫ w.hom ≫ δS.hom ≫ κ.hom
  calc
    _ = (E).map u.hom ≫ (E).map δR.hom ≫ (E).map γ.hom ≫ θ.hom := by
      rw [(E).map_comp, (E).map_comp, Category.assoc, Category.assoc]
    _ = (E).map u.hom ≫ (E).map δR.hom ≫ μ.inv ≫ homologyMap b.hom n ≫ κ.hom :=
      congrArg (fun z ↦ (E).map u.hom ≫ (E).map δR.hom ≫ z) hc'.symm
    _ = _ := (reassoc_of% hp) κ.hom

end QtSelection.Geometry.Canonical
