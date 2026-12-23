import QtSelection.Geometry.Canonical.ClosedImmersionStalkTopDualData
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPointExt
import QtSelection.Geometry.Canonical.RegularImmersionAffineNeighborhood

/-!
# The stalk top dual data induced by an actual affine neighborhood
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential RingTheory.Sequence
open QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

section Frame

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) [Fact (x ∈ U)]
  (M : X.Modules) [M.IsQuasicoherent] (v : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(X, U))

/-- The frame obtained by localization has the germ of the original unit
frame as its unit vector. -/
theorem schemeModuleAffineOpenPointFrame_symm_one :
    (schemeModuleAffineOpenPointFrame x M hU v).symm 1 = schemeModuleStalkGerm M x U Fact.out (v.symm 1) := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := schemeModuleOpenPointStalkAlgebra x (Fact.out : x ∈ U)
  let e := schemeModuleAffineOpenPointStalkIso x M hU
  change e.hom ((1 : X.presheaf.stalk x) ⊗ₜ[Γ(X, U)] v.symm 1) = _
  exact (schemeModuleAffineOpenPointStalkIso_hom_tmul x M hU 1 (v.symm 1)).trans (one_smul _ _)

end Frame

set_option hygiene false
local notation "x" => i y
local notation "hx" => (Fact.out : i y ∈ U)
local notation "V" => i ⁻¹ᵁ U
local notation "Sec" => Γ(Y, U)
local notation "QuotSec" => Γ(X, i ⁻¹ᵁ U)
local notation "Stk" => Y.presheaf.stalk (i y)
local notation "QuotStk" => X.presheaf.stalk y
local notation "W" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "aKR" => ((affineBaseSections κ f).app (op U)).hom.toAlgebra
local notation "aKB" => ((affineBaseSections κ (i ≫ f)).app (op V)).hom.toAlgebra
local notation "aKS" => affineBaseStalkAlgebra κ f x
local notation "aKD" => affineBaseStalkAlgebra κ (i ≫ f) y
local notation "aRS" => (Y.presheaf.germ U (i y) hx).hom.toAlgebra
local notation "aBD" => (X.presheaf.germ (i ⁻¹ᵁ U) y hx).hom.toAlgebra
set_option hygiene true

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}} {i : X ⟶ Y} [IsClosedImmersion i]
  {f : Y ⟶ Spec (CommRingCat.of κ)} {M : X.Modules} [M.IsQuasicoherent]
  {U : Y.Opens} {k s : ℕ} (a : ClosedImmersionAffineTopDualData κ i f M U k s)
  (y : X) [Fact (i y ∈ U)]

/-- The affine equations, finite free bases, and section frame extend to
the literal stalks of the closed immersion. -/
def ClosedImmersionAffineTopDualData.atPoint [(W).IsQuasicoherent] :
    ClosedImmersionStalkTopDualData κ i f M y k s := by
  let _ : Algebra κ Sec := aKR
  let _ : Algebra κ QuotSec := aKB
  let _ : Algebra κ Stk := aKS
  let _ : Algebra κ QuotStk := aKD
  let _ : Algebra Sec Stk := aRS
  let _ : Algebra QuotSec QuotStk := aBD
  let _ : IsScalarTower κ Sec Stk := isScalarTower_affineBaseSections_stalk κ f x U hx
  let _ : IsScalarTower κ QuotSec QuotStk := isScalarTower_affineBaseSections_stalk κ (i ≫ f) y V hx
  let _ : Module.Flat Sec Stk := schemeModuleAffineOpenPointFlat a.affine x
  let _ : IsLocalization (a.affine.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl Stk :=
    a.affine.isLocalization_stalk ⟨x, hx⟩
  let hV := a.affine.preimage i
  let _ : IsLocalization (hV.primeIdealOf ⟨y, hx⟩).asIdeal.primeCompl QuotStk := hV.isLocalization_stalk ⟨y, hx⟩
  let _ : Algebra.FormallyEtale Sec Stk := Algebra.FormallyEtale.of_isLocalization
    (a.affine.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  let _ : Algebra.FormallyEtale QuotSec QuotStk := Algebra.FormallyEtale.of_isLocalization
    (hV.primeIdealOf ⟨y, hx⟩).asIdeal.primeCompl
  let _ : Algebra.FormallySmooth κ Sec := a.ambientSmooth
  let _ : Algebra.FormallySmooth κ QuotSec := a.sourceSmooth
  let _ : Fact (y ∈ V) := ⟨hx⟩
  let _ : Module QuotSec (schemeModuleStalk M y) := Module.compHom _ (algebraMap QuotSec QuotStk)
  let _ : IsScalarTower QuotSec QuotStk (schemeModuleStalk M y) := IsScalarTower.of_compHom _ _ _
  let g := schemeModuleAffineOpenPointGerm_isBaseChange y M hV
  let c := KaehlerDifferential.isBaseChange_of_formallyEtale κ QuotSec QuotStk
  refine {
    equations := algebraMap Sec Stk ∘ a.equations
    equations_generate := ?_
    equations_regular := ?_
    ambientSmooth := Algebra.FormallySmooth.comp κ Sec Stk
    sourceSmooth := Algebra.FormallySmooth.comp κ QuotSec QuotStk
    index := a.index
    indexFintype := a.indexFintype
    moduleBasis := g.basis a.moduleBasis
    cotangentBasis := c.basis a.cotangentBasis
    frame := schemeModuleAffineOpenPointFrame x (W) a.affine a.frame }
  · rw [← List.map_ofFn, ← Ideal.map_ofList, a.equations_generate]
    exact (closedImmersion_stalkKernel_eq_map_app i a.affine y hx).symm
  · rw [← List.map_ofFn]
    exact a.equations_regular.of_flat

end QtSelection.Geometry.Canonical
