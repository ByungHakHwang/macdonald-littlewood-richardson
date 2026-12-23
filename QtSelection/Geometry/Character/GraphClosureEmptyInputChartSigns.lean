import QtSelection.Geometry.Character.GraphClosureEmptyInputChartQuotient
import QtSelection.Geometry.Character.GraphClosureEmptyInputSign
import QtSelection.Geometry.Character.GraphClosureEmptyInputSignFrame
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartAction
import QtSelection.Geometry.Character.GraphClosureGlobalSignSectionEquiv

/-!
# Affine coordinates for the actual single-input sign eigensheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Geometry.Canonical
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] graphAmbientCoefficientEquiv_invPair graphAmbientCoefficientEquiv_symm_invPair

private abbrev Permutations (_ : Type u) (n : ℕ) := Equiv.Perm (OrderedLabel.{u} n)

set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "I" => singleOrderedChartMatchingIdeal K D L R
local notation "hI" => singleOrderedChartMatchingIdeal_map_relabel K D L R hn
local notation "c" => emptyInputHilbertChart K D L R hn
local notation "aIn" => emptyInputOrderedInputChart K D L R hn
local notation "In" => emptyInputOrderedInputModule K hn
local notation "Match" => emptyInputOrderedMatchingModule K hn
local notation "ρIn" => emptyInputOrderedInputModuleAction K hn
local notation "ρMatch" => emptyInputOrderedMatchingModuleAction K hn
local notation "ρI" => orderedChartFiberLabelRepresentation K D R hn
local notation "V" => (c).opensRange
local notation "eIn" => emptyInputOrderedInputChartSectionsEquiv K D L R hn
local notation "eMatch" => emptyInputOrderedMatchingChartSectionsEquiv K D L R hn
local notation "InputSign" => emptyInputOrderedInputSignSheaf K hn
local notation "MatchingSign" => emptyInputOrderedMatchingSignSheaf K hn
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (D L : FerrersIndex.{u} n)
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n)

local notation "χ" => (fun σ : Permutations K n ↦ (Equiv.Perm.sign σ : ℤ))
local notation "ρQ" => (fun σ : Permutations K n ↦ (emptyInputChartQuotientRelabel K D R hn I hI σ).toLinearMap)

private theorem emptyInputOrderedInputChart_relabel (σ : Permutations K n) :
    Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K D R σ).toRingHom) ≫ aIn =
      aIn ≫ emptyInputOrderedInputsRelabel K hn σ := by
  let m := Spec.map (CommRingCat.ofHom (orderedChartFiberRelabel K D R σ).toRingHom)
  have hBase : m ≫ Spec.algebraMap R A = Spec.algebraMap R A :=
    spec_algHom_comp_algebraMap (orderedChartFiberRelabel K D R σ)
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyInputOrderedInputChart_toInput,
      emptyInputOrderedInputsRelabel_fst, emptyInputOrderedInputChart_toInput_assoc]
    exact orderedGraphChartFiberPoint_relabel K D R hn σ
  · simp only [Category.assoc, emptyInputOrderedInputsRelabel_snd, emptyInputOrderedInputChart_toOutput]
    rw [← Category.assoc m (Spec.algebraMap R A), hBase]

variable [IsOpenImmersion (emptyInputHilbertChart K D L R hn)]

private theorem singleOrderedInputChartSections_action (σ : Permutations K n) (x : Γ(In, V)) :
    eIn ((ρIn σ).asHom.app V x) = ρI σ (eIn x) :=
  graphChartSections_mapOver (emptyInputOrderedInputChart_isPullback K D L R hn)
    (emptyInputOrderedInputChart_isPullback K D L R hn) (emptyInputOrderedInputsRelabel K hn σ)
    (emptyInputOrderedInputsRelabel_toAmbient K hn σ) (orderedChartFiberRelabel K D R σ).toRingHom
    (emptyInputOrderedInputChart_relabel K D L R hn σ) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

private theorem singleOrderedMatchingChartSections_action (σ : Permutations K n) (y : Γ(Match, V)) :
    eMatch ((ρMatch σ).asHom.app V y) = ρQ σ (eMatch y) := by
  let f := emptyInputOrderedModuleRestriction K hn
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eMatch y)
  let x : Γ(In, V) := (eIn).symm a
  have hQuot (z : Γ(In, V)) : eMatch (f.app V z) = Ideal.Quotient.mk I (eIn z) :=
    emptyInputOrderedRestriction_chart_quotient K D L R hn z
  have hLift : f.app V x = y :=
    (eMatch).injective (by rw [hQuot, show eIn x = a from (eIn).apply_symm_apply a, ha])
  have hComm : (ρMatch σ).asHom.app V (f.app V x) = f.app V ((ρIn σ).asHom.app V x) := by
    have e := congrArg (fun k : In ⟶ Match ↦ k.app V x) (emptyInputOrderedModuleRestriction_equivariant K hn σ)
    simpa only [f, Hom.comp_app, ConcreteCategory.comp_apply] using e.symm
  rw [← hLift, hComm, hQuot, singleOrderedInputChartSections_action, hQuot]
  exact (emptyInputChartQuotientRelabel_mk K D R hn I hI σ (eIn x)).symm

/-- The native input sign sections are the sign eigenspace of the ordered fiber ring. -/
def emptyInputChartInputSignEquiv : Γ(InputSign, V) ≃ₛₗ[(graphAmbientCoefficientEquiv c).toRingHom]
    emptyInputChartSignSpace K D R hn :=
  graphSignSectionsEquivOfSemilinear V (ρIn) χ (graphAmbientCoefficientEquiv c)
    (graphChartSectionsSemilinearEquiv c (emptyInputOrderedInputChart_isPullback K D L R hn))
    (ρI) (singleOrderedInputChartSections_action K D L R hn)

/-- The native matching sign sections are the sign eigenspace of the matching quotient. -/
def emptyInputChartMatchingSignEquiv : Γ(MatchingSign, V) ≃ₛₗ[(graphAmbientCoefficientEquiv c).toRingHom]
    emptyInputChartQuotientSignSpace K D R hn I hI :=
  graphSignSectionsEquivOfSemilinear V (ρMatch) χ (graphAmbientCoefficientEquiv c)
    (graphChartSectionsSemilinearEquiv c (emptyInputOrderedMatchingChart_isPullback K D L R hn))
    (ρQ) (singleOrderedMatchingChartSections_action K D L R hn)

/-- On the native sign sections, restriction is literally the ordered matching quotient. -/
theorem emptyInputChartSignRestriction_quotient (x : Γ(InputSign, V)) :
    (emptyInputChartMatchingSignEquiv K D L R hn ((emptyInputOrderedSignRestriction K hn).app V x) : A ⧸ I) =
      Ideal.Quotient.mk I (emptyInputChartInputSignEquiv K D L R hn x : A) := by
  unfold emptyInputChartMatchingSignEquiv emptyInputChartInputSignEquiv
  simp only [graphSignSectionsEquivOfSemilinear_apply_coe]
  change eMatch ((schemeModuleSignEigensheafι (ρMatch) χ).app V ((emptyInputOrderedSignRestriction K hn).app V x)) =
    Ideal.Quotient.mk I (eIn ((schemeModuleSignEigensheafι (ρIn) χ).app V x))
  rw [← emptyInputOrderedRestriction_chart_quotient K D L R hn]
  apply congrArg (eMatch)
  exact congrArg (fun φ : InputSign ⟶ Match ↦ φ.app V x) (emptyInputOrderedSignRestriction_ι K hn)

end QtSelection.Geometry.Character
