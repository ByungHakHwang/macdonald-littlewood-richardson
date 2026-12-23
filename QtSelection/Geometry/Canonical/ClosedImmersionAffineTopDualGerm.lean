import QtSelection.Geometry.Canonical.ClosedImmersionAffineTopDualPoint
import QtSelection.Geometry.Canonical.ClosedImmersionAffineOpenStalkCoefficients
import QtSelection.Geometry.Canonical.ClosedImmersionTopDualTargetGerm
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPointExtGenerators
import QtSelection.Geometry.Canonical.FiniteFreeQuotientExtBaseChangeCanonical
import QtSelection.Geometry.Canonical.AffineTopExtCotangentBaseChange

/-!
# The native top Ext comparison commutes with affine germs
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex
open Opposite KaehlerDifferential RingTheory.Sequence
open QtSelection.Algebra
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 2750000

set_option hygiene false
local notation "x" => i y
local notation "hx" => (Fact.out : i y ∈ U)
local notation "V" => i ⁻¹ᵁ U
local notation "Rsec" => Γ(Y, U)
local notation "Bsec" => Γ(X, i ⁻¹ᵁ U)
local notation "Sstk" => Y.presheaf.stalk (i y)
local notation "Dstk" => X.presheaf.stalk y
local notation "W" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "Q" => relativeExteriorCotangentSheaf κ (i ≫ f) s
local notation "Push" => Scheme.Modules.pushforward i
local notation "G" => schemeModuleSectionsOnOpen U
local notation "G₁" => Functor.mapHomologicalComplex (G) (ComplexShape.up ℤ)
local notation "F" => schemeModuleStalkFunctor Y x
local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)
local notation "aKR" => ((affineBaseSections κ f).app (op U)).hom.toAlgebra
local notation "aKB" => ((affineBaseSections κ (i ≫ f)).app (op V)).hom.toAlgebra
local notation "aKS" => affineBaseStalkAlgebra κ f x
local notation "aKD" => affineBaseStalkAlgebra κ (i ≫ f) y
local notation "aRS" => (Y.presheaf.germ U (i y) hx).hom.toAlgebra
local notation "aBD" => (X.presheaf.germ (i ⁻¹ᵁ U) y hx).hom.toAlgebra
local notation "aRD" => ((i.app U) ≫ X.presheaf.germ (i ⁻¹ᵁ U) y hx).hom.toAlgebra
local notation "qTop" => (k + 1)
set_option hygiene true

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}} {i : X ⟶ Y} [IsClosedImmersion i]
  {f : Y ⟶ Spec (CommRingCat.of κ)} {M : X.Modules} [M.IsQuasicoherent]
  {U : Y.Opens} {k s : ℕ} (a : ClosedImmersionAffineTopDualData κ i f M U k s)
  (y : X) [Fact (i y ∈ U)]

local instance topDualGermAffineQuotientAlgebra : Algebra Rsec Bsec := (i.app U).hom.toAlgebra
local instance topDualGermStalkQuotientAlgebra : Algebra Sstk Dstk := (i.stalkMap y).hom.toAlgebra

/-- The native affine top dual section comparison induces the intrinsic
stalk map of the closed immersion at every point of its image. -/
theorem ClosedImmersionAffineTopDualData.sectionsEquiv_germ [(W).IsQuasicoherent]
    (K : CochainComplex Y.Modules ℤ) (d : ℤ) (e : K.homology 0 ≅ (Push).obj M)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [CochainComplex.IsStrictlyLE ((F₁).obj K) d]
    [CochainComplex.IsGE ((F₁).obj K) 0] [CochainComplex.IsLE ((F₁).obj K) 0]
    [∀ j : ℤ, Module.Finite Rsec (((G₁).obj K).X j)]
    [∀ j : ℤ, Module.Projective Rsec (((G₁).obj K).X j)]
    [∀ j : ℤ, Projective (((G₁).obj K).X j)] [∀ j : ℤ, Projective (schemeModuleStalk (K.X j) x)]
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hD : ∀ j : ℤ, ((schemeModuleReflectedInternalHom K (W)).X j).IsQuasicoherent)
    (hEval : ∀ j : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X j) (W) x))
    (hTarget : Function.Bijective (schemeModuleInternalHomStalkEval M (Q) y))
    (z : Γ((schemeModuleReflectedInternalHom K (W)).homology (qTop : ℕ), U)) :
    (a.atPoint y).stalkEquiv K d e hEval hTarget
        (schemeModuleStalkGerm ((schemeModuleReflectedInternalHom K (W)).homology (qTop : ℕ)) x U hx z) =
      schemeModuleStalkGerm ((Push).obj (schemeModuleInternalHom M (Q))) x U hx
        (a.sectionsEquiv K d e hK hD z) := by
  let _ : Algebra κ Rsec := aKR
  let _ : Algebra κ Bsec := aKB
  let _ : Algebra κ Sstk := aKS
  let _ : Algebra κ Dstk := aKD
  let _ : Algebra Rsec Sstk := aRS
  let _ : Algebra Bsec Dstk := aBD
  let _ : Algebra Rsec Dstk := aRD
  let hT := closedQuotientAmbientStalkScalarTowers i y hx
  let _ : IsScalarTower Rsec Bsec Dstk := hT.1
  let _ : IsScalarTower Rsec Sstk Dstk := hT.2
  let _ : IsScalarTower κ Rsec Bsec := affineSectionCotangent_isScalarTower κ i f U
  let _ : IsScalarTower κ Rsec Sstk := isScalarTower_affineBaseSections_stalk κ f x U hx
  let _ : IsScalarTower κ Bsec Dstk := isScalarTower_affineBaseSections_stalk κ (i ≫ f) y V hx
  let _ : IsScalarTower κ Sstk Dstk := closedImmersionStalkCotangentScalarTower (κ := κ) (i := i) (f := f) (y := y)
  let _ : Module.Flat Rsec Sstk := schemeModuleAffineOpenPointFlat a.affine x
  let _ : Fact (y ∈ V) := ⟨hx⟩
  let P := (Push).obj M
  let _ : P.IsQuasicoherent := isQuasicoherent_affinePushforward i M
  let ax := a.atPoint y
  let _ : Algebra.FormallySmooth κ Rsec := a.ambientSmooth
  let _ : Algebra.FormallySmooth κ Bsec := a.sourceSmooth
  let _ : Algebra.FormallySmooth κ Sstk := ax.ambientSmooth
  let _ : Algebra.FormallySmooth κ Dstk := ax.sourceSmooth
  let hV := a.affine.preimage i
  let _ : IsLocalization (hV.primeIdealOf ⟨y, hx⟩).asIdeal.primeCompl Dstk := hV.isLocalization_stalk ⟨y, hx⟩
  let _ : Algebra.FormallyEtale Bsec Dstk := Algebra.FormallyEtale.of_isLocalization
    (hV.primeIdealOf ⟨y, hx⟩).asIdeal.primeCompl
  let U₀ := Γ(M, V)
  let Uₓ := schemeModuleStalk M y
  let _ : Module Rsec U₀ := Module.compHom _ (i.app U).hom
  let _ : IsScalarTower Rsec Bsec U₀ := IsScalarTower.of_compHom _ _ _
  let _ : Module Sstk Uₓ := Module.compHom _ (i.stalkMap y).hom
  let _ : IsScalarTower Sstk Dstk Uₓ := IsScalarTower.of_compHom _ _ _
  let _ : Module Bsec Uₓ := Module.compHom _ (algebraMap Bsec Dstk)
  let _ : IsScalarTower Bsec Dstk Uₓ := IsScalarTower.of_compHom _ _ _
  let _ : Fintype a.index := a.indexFintype
  let b := a.moduleBasis
  let bx : Module.Basis a.index Dstk Uₓ := ax.moduleBasis
  let l := schemeModuleOpenPointGerm (U := V) y M
  let hL := schemeModuleAffineOpenPointGerm_isBaseChange y M hV
  have hl (j : a.index) : l (b j) = bx j := (hL.basis_apply b j).symm
  let g := closedQuotientCotangentCoefficient κ (B := Bsec) (D := Dstk)
  let hg := closedQuotientCotangentCoefficient_isBaseChange κ (B := Bsec) (D := Dstk)
  let Tmap := closedQuotientCotangentSpaceCoefficient κ (R := Rsec) (S := Sstk) (B := Bsec) (D := Dstk)
  let Cmap := closedQuotientConormalCoefficient (R := Rsec) (S := Sstk) (B := Bsec) (D := Dstk)
  let hGen := ax.equations_generate
  let hReg := ax.equations_regular
  let hc := closedQuotientConormalCoefficient_isBaseChange a.equations a.equations_regular hReg
    a.equations_generate hGen
  have hC j : Cmap (regularQuotientConormalBasis (S := Bsec) a.equations
      a.equations_generate a.equations_regular j) =
      regularQuotientConormalBasis (S := Dstk) ax.equations hGen hReg j :=
    closedQuotientConormalCoefficient_basis a.equations a.equations_regular hReg a.equations_generate hGen j
  let hB := i.app_surjective U a.affine
  let hS := i.stalkMap_surjective y
  let hSplit := closedQuotientCotangentSplit_coefficient κ (R := Rsec) (S := Sstk) (B := Bsec) (D := Dstk) hB hS
  let w := a.quotientFrame
  let wx := ax.quotientFrame
  have hW : exteriorCoefficientMap (A := Dstk) (qTop + s) Tmap (w.symm 1) = wx.symm 1 := by
    calc
      _ = closedQuotientAmbientDeterminantStalkMap κ i f y (qTop + s)
          (schemeModuleStalkGerm (W) x U hx (a.frame.symm 1)) :=
        (congrArg (exteriorCoefficientMap (A := Dstk) (qTop + s) Tmap) a.quotientFrame_symm_one).trans
          (closedQuotientAmbientDeterminantStalkMap_affineGerm κ i f y hx (qTop + s) a.affine (a.frame.symm 1))
      _ = _ := (congrArg (closedQuotientAmbientDeterminantStalkMap κ i f y (qTop + s))
        (schemeModuleAffineOpenPointFrame_symm_one a.affine x (W) a.frame).symm).trans ax.quotientFrame_symm_one.symm
  let eU := closedImmersionAffineOpenStalkIso i y M a.affine
  let q := closedImmersionModulePushforwardStalkIso i M y
  let e₀ := schemeModuleAffineOpenResolutionIso a.affine K P hK e
  let eR := schemeModuleAffineOpenExtEquiv a.affine K P (W) d e hK hD a.frame qTop
  let ex := schemeModuleNativeStalkExtFromResolutionEquiv (X := Y) x K P (W) d e ax.frame hEval qTop
  let J := (linearExtFunctor Sstk (ModuleCat.{u} Sstk) qTop).flip.obj (ModuleCat.of Sstk Sstk)
  let H := (schemeModuleReflectedInternalHom K (W)).homology (qTop : ℕ)
  let ξ := eR.symm z
  let ξx := J.map q.inv.op (ex.symm (schemeModuleStalkGerm H x U hx z))
  have ht (u : U₀) : eU.hom ((1 : Sstk) ⊗ₜ[Rsec, algebraMap Rsec Sstk] u) = l u :=
    closedImmersionAffineOpenStalkIso_hom_one_tmul i y M a.affine u
  let hComp := finiteFreeQuotientTopExtFlatBaseChangeIso_eq_of_tmul a.equations a.equations_generate hB
    a.equations_regular hGen hS hReg b bx ((G₁).obj K) d e₀ eU l hl ht
  let bc := finiteFreeQuotientTopExtFlatBaseChangeIso a.equations a.equations_generate hB
    a.equations_regular hGen hS hReg b bx
  let t := (1 : Sstk) ⊗ₜ[Rsec, algebraMap Rsec Sstk] ξ
  have hξ : ξx = bc.hom t :=
    (schemeModuleAffineOpenExtEquiv_point_germ a.affine x K P (W) d e hK hD a.frame hEval qTop _ q z).trans
      (congrArg (fun v ↦ v.hom t) hComp)
  let ψ := extFiniteFreeRegularCotangentEquiv a.equations a.equations_generate hB
    a.equations_regular b w a.cotangentBasis a.split
  let ψx := extFiniteFreeRegularCotangentEquiv ax.equations hGen hS hReg bx wx ax.cotangentBasis ax.split
  let eF := closedImmersionAffineTopDualTargetSectionsEquiv κ i f a.affine M s
  let eFx := closedImmersionStalkTopDualTargetEquiv κ i f y M s hTarget
    (relativeExteriorCotangentStalkEquiv κ (i ≫ f) s y)
  let τ := a.sectionsEquiv K d e hK hD z
  let Ht := (Push).obj (schemeModuleInternalHom M (Q))
  apply eFx.injective
  change eFx (eFx.symm (ψx ξx)) = eFx (schemeModuleStalkGerm Ht x U hx τ)
  rw [eFx.apply_symm_apply, hξ]
  let η : Uₓ →ₗ[Dstk] (⋀[Dstk]^s Ω[Dstk⁄κ]) := eFx (schemeModuleStalkGerm Ht x U hx τ)
  change ψx (bc.hom t) = η
  apply bx.ext
  intro j
  rw [← hl j]
  have hAffine : eF τ = ψ ξ := eF.apply_symm_apply _
  have hTarget' := closedImmersionTopDualTargetCoords_germ κ i f a.affine y hx M s hTarget τ (b j)
  calc
    _ = exteriorCoefficientMap (A := Dstk) s g (ψ ξ (b j)) :=
      (extFiniteFreeRegularCotangentEquiv_baseChange_eval a.equations a.equations_generate hB
        a.equations_regular hGen hS hReg b bx l hl hc hC Tmap hg a.cotangentBasis a.split ax.split
          hSplit.1 hSplit.2 w wx hW ξ (b j)).symm
    _ = exteriorCoefficientMap (A := Dstk) s g ((show U₀ →ₗ[Bsec] (⋀[Bsec]^s Ω[Bsec⁄κ]) from eF τ) (b j)) :=
      congrArg (fun α : U₀ →ₗ[Bsec] (⋀[Bsec]^s Ω[Bsec⁄κ]) ↦ exteriorCoefficientMap (A := Dstk) s g (α (b j))) hAffine.symm
    _ = _ := hTarget'.symm

end QtSelection.Geometry.Canonical
