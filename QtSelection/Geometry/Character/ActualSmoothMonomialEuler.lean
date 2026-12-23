import QtSelection.Geometry.Character.MonomialMatchingMacdonaldTrace
import QtSelection.Geometry.Character.MonomialMatchingStalkEuler
import QtSelection.Geometry.Character.WeightedConormalNormalization

/-!
# The Euler hook identity at an actual smooth monomial graph point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open Replication MonomialChart.Atlas QtSelection.Macdonald

set_option quotPrecheck false
set_option hygiene false
local notation "hsum" => Nat.add_pos_left hn m
local notation "ι" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "D" => DiagramTriple.left T
local notation "E" => DiagramTriple.right T
local notation "L" => DiagramTriple.output T
local notation "hD" => And.left h
local notation "hE" => And.left (And.right h)
local notation "hL" => And.right (And.right h)
local notation "X" => monomialFerrersIndexOfCard D hD
local notation "Y" => monomialFerrersIndexOfCard E hE
local notation "Z" => monomialFerrersIndexOfCard L hL
local notation "geomA" => (Units.map (RingHom.toMonoidHom l) (Units.mk0 qParameter qParameter_ne_zero))⁻¹
local notation "geomB" => Units.map (RingHom.toMonoidHom l) (Units.mk0 tParameter tParameter_ne_zero)
local notation "a" => (geomA)⁻¹
local notation "b" => (geomB)⁻¹
set_option hygiene true

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (T : DiagramTriple) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes T.diagram n m)
variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]

variable (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
variable (l : QTField →+* K)

include l in
/-- The Euler hook product at a smooth point of the original union graph
equals the stable Macdonald coefficient, and the LR value is one. -/
theorem stableStructureCoeff_eq_eulerHookProduct_at_actualSmoothMonomial
    (hSocle : punctualOrderedFiberSocleOne K)
    (hz : z ≫ ι = globalGraphMonomialPoint K T.diagram hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hn hm hsum).smoothLocus) :
    ∃ V : Submodule K (DiagramTangentFamily K T.diagram),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K T.diagram hn hm h φ) ∧
      LR.coefficient D E L = 1 ∧ stableStructureCoeff D E L = hookProduct (eulerHookTable K T.diagram V) := by
  obtain ⟨germ, _⟩ := exists_monomialGraphChartGerm K hn hm z T.diagram h hz
  obtain ⟨V, s, hV, hEuler⟩ := exists_monomialGraphMatchingSignHookEuler_stable
    K X Y Z hn hm z germ T.diagram h hSocle l hz hSmooth
  let r := max s (2 * (n + m))
  have hTrace := monomialMatchingSignEulerTrace_eq_actualGraphStalk K D E L hD hE hL hn hm z germ l hSocle hz r
  have hChar := hTrace.trans (hEuler r (le_max_left _ _))
  rw [monomialMatchingSignEulerTrace_stable K D E L hD hE hL hn hm a b r (le_max_right _ _),
    monomialMatchingSignEulerTrace_eq_mapped_structureCoeff K D E L hD hE hL hn hm l] at hChar
  let x : ℕ := (∑ j, (ferrersWords X j).1) + ∑ j, (ferrersWords Y j).1
  let y : ℕ := (∑ j, (ferrersWords X j).2) + ∑ j, (ferrersWords Y j).2
  have ha : ((a : Kˣ) : K) = l qParameter := by rw [inv_inv]; rfl
  have hb : ((b : Kˣ) : K) = l tParameter⁻¹ := by simp [map_inv₀]
  change _ = (((a : Kˣ) : K) ^ x * ((b : Kˣ) : K) ^ y) * l (tangentConormalEulerProduct K T V) at hChar
  rw [ha, hb] at hChar
  exact ⟨V, hV, stableStructureCoeff_eq_eulerHookProduct_of_weighted_conormal_character K l T V x y
    (by simpa only [mul_assoc] using hChar)⟩

include l in
/-- The Euler formula can be used with any submodule already identified
with the actual tangent lifts of the smooth monomial graph point. -/
theorem stableStructureCoeff_eq_eulerHookProduct_of_actualSmoothMonomial
    (hSocle : punctualOrderedFiberSocleOne K)
    (hz : z ≫ ι = globalGraphMonomialPoint K T.diagram hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hn hm hsum).smoothLocus)
    (V : Submodule K (DiagramTangentFamily K T.diagram))
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K T.diagram hn hm h φ) :
    LR.coefficient D E L = 1 ∧ stableStructureCoeff D E L = hookProduct (eulerHookTable K T.diagram V) := by
  obtain ⟨W, hW, hCoeff⟩ := stableStructureCoeff_eq_eulerHookProduct_at_actualSmoothMonomial K T hn hm h z l
    hSocle hz hSmooth
  have hEq : W = V := Submodule.ext fun x ↦ (hW x).trans (hV x).symm
  exact hEq ▸ hCoeff

end QtSelection.Geometry.Character
