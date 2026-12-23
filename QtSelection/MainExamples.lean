import QtSelection.FirstOrder.StanleyChoices
import QtSelection.Geometry.Character.HaimanFlatSocle
import QtSelection.Geometry.Replication.EqualInputsExample
import QtSelection.Geometry.Replication.NonlocalSelectionExample
import QtSelection.Geometry.Replication.PrimitiveExample
import QtSelection.Geometry.Replication.StanleySelectionExample

/-!
# Examples of hook products and selections
-/

noncomputable section

namespace QtSelection.MainResults

open AlgebraicGeometry Examples Geometry.Character Geometry.MonomialChart.Atlas Geometry.Replication

private theorem exampleFlat (n : ℕ) (hn : 0 < n) : Flat (isospectralToHilbert ℂ hn) :=
  (isospectralFlat_and_punctualSocle ℂ).1 n hn

private theorem exampleSocle : punctualOrderedFiberSocleOne ℂ :=
  (isospectralFlat_and_punctualSocle ℂ).2

/-- The stretched first-order function of the Stanley example. -/
theorem stanleyExampleFirstOrder :
    stanleyExample.computeStretchedFirstOrder = stanleyExamplePhi :=
  stanleyExample_firstOrder exampleFlat exampleSocle

/-- Stanley's example has exactly six selections that give the coefficient. -/
theorem stanleyExampleSelections : stanleyExampleCorrectSelections.card = 6 :=
  stanleyExample_correctSelections_card

/-- The coefficient of the triple with two equal inputs `(2,1)` and output `(3,3)`. -/
theorem equalInputsExampleCoefficient :
    Macdonald.stableStructureCoeff equalInputsExample.left equalInputsExample.right
      equalInputsExample.output =
      (1 - qParameter) * (1 + tParameter) / (1 - qParameter * tParameter) :=
  equalInputsExample_coeff_rational

/-- The hook exponents of the triple `(5,4)`, `(5,4)`, `(8,7,3)`. -/
theorem primitiveExampleCoefficient :
    Macdonald.stableStructureCoeff FirstOrder.primitiveExample.left
      FirstOrder.primitiveExample.right FirstOrder.primitiveExample.output =
      hookProduct primitiveExampleExponents :=
  primitiveExample_coefficient exampleFlat exampleSocle

/-- Two LR-one triples agree in the arm, the leg, the row length and the column
length of a cell of the output, but every selection for the first omits this
cell and every selection for the second contains it. -/
theorem nonlocalExample :
    (LR.coefficient nonlocalTriple.left nonlocalTriple.right nonlocalTriple.output = 1 ∧
      LR.coefficient nonlocalStarTriple.left nonlocalStarTriple.right nonlocalStarTriple.output = 1) ∧
    (∀ S ⊆ nonlocalTriple.taggedCells,
      Macdonald.stableStructureCoeff nonlocalTriple.left nonlocalTriple.right nonlocalTriple.output =
        nonlocalTriple.selectedCellProduct S → nonlocalOutputCell ∉ S) ∧
    (∀ S ⊆ nonlocalStarTriple.taggedCells,
      Macdonald.stableStructureCoeff nonlocalStarTriple.left nonlocalStarTriple.right
        nonlocalStarTriple.output = nonlocalStarTriple.selectedCellProduct S → nonlocalOutputCell ∈ S) :=
  ⟨nonlocalExample_lrOne, nonlocalExample_allSelections⟩

end QtSelection.MainResults
