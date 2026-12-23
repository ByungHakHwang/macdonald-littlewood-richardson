import QtSelection.FirstOrder.StanleyExample
import QtSelection.FirstOrder.Stretched
import QtSelection.Geometry.Replication.ConditionalReplication
import QtSelection.FirstOrder.UnrestrictedReplication
import QtSelection.LR.Horn.Spectra.TwoBlockHornComplete

/-!
# The stretched first-order data in Stanley's example
-/

noncomputable section

open AlgebraicGeometry QtSelection Macdonald YoungDiagram

namespace QtSelection.Examples

/-- The stretched first-order integers associated with the six exponent blocks. -/
def stanleyExamplePhi (r : ℕ) : ℤ :=
  (if 0 < r ∧ r ≤ 5 then -3 else 0) +
  (if 1 < r ∧ r ≤ 6 then 2 else 0) +
  (if 2 < r ∧ r ≤ 7 then 1 else 0) +
  (if 7 < r ∧ r ≤ 12 then -2 else 0) +
  (if 8 < r ∧ r ≤ 13 then 1 else 0) +
  (if 9 < r ∧ r ≤ 14 then 1 else 0)

theorem stanley_height : stanleyExample.output.colLen 0 = 5 := by
  rw [YoungDiagram.colLen_eq_card]
  decide

private theorem stanley_support :
    stanleyExampleExponents.support = {(0,0),(0,1),(0,2),(1,2),(1,3),(1,4)} := by
  ext h
  simp only [stanleyExampleExponents, Finsupp.mem_support_iff, Finsupp.add_apply,
    Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h₀ : h = (0,0)
  · subst h
    decide
  by_cases h₁ : h = (0,1)
  · subst h
    decide
  by_cases h₂ : h = (0,2)
  · subst h
    decide
  by_cases h₃ : h = (1,2)
  · subst h
    decide
  by_cases h₄ : h = (1,3)
  · subst h
    decide
  by_cases h₅ : h = (1,4)
  · subst h
    decide
  simp [h₀, h₁, h₂, h₃, h₄, h₅, Ne.symm h₀, Ne.symm h₁, Ne.symm h₂,
    Ne.symm h₃, Ne.symm h₄, Ne.symm h₅]

open Geometry.Character Geometry.MonomialChart.Atlas LR.Horn

variable (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
variable (hSocle : punctualOrderedFiberSocleOne ℂ)

include hFlat hSocle in
/-- The actual stretched first-order computation gives the values of the example. -/
theorem stanleyExample_firstOrder :
    stanleyExample.computeStretchedFirstOrder = stanleyExamplePhi := by
  funext r
  rw [DiagramTriple.computeStretchedFirstOrder_eq, DiagramTriple.stretchedFirstOrder, stanley_height]
  let U := stanleyExample.stretch 5
  change FirstOrder.diagramPhi r U.left U.right U.output = _
  have hRep : stableStructureCoeff U.left U.right U.output = hookProduct (replicateHookTable 5 stanleyExampleExponents) :=
    stanleyExample.stableStructureCoeff_stretch_eq_replicateHookProduct_of_LROne
      hFlat hSocle ressayreSufficiency (by decide) stanleyExample_lrCoefficient stanleyExampleExponents
      stanleyExample_stableStructureCoeff
  rw [← FirstOrder.diagramPhiTable_apply, stableStructureCoeff_hookLengthExponents _ _ _ _ hRep,
    hookLengthExponents_replicateHookTable_eq_intervalSum, stanley_support]
  simp [Finset.sum_insert, stanleyExampleExponents, Finsupp.single_apply, stanleyExamplePhi, add_assoc]

end QtSelection.Examples
