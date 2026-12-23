import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedOverlapComplex
import QtSelection.Algebra.SplitComplexDeterminantNaturality
import QtSelection.Algebra.QuotientLineNaturality

/-!
# The determinant of the adapted tangent complex on an overlap
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.NestedCommutator

open QtSelection.Algebra MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)


variable {R ι : Type*} [CommRing R] [Nontrivial R] [Fintype ι] [DecidableEq ι]
  {e d : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint R d)

local notation "Vec" => (Option ι → R)
local notation "Big[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint T))
local notation "Small[" T "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint T))
local notation "Ker[" T "]" => LinearMap.ker (lineMoment (AdaptedNestedPoint.x T) (AdaptedNestedPoint.y T))
local notation "Img[" T "]" => LinearMap.ker (canonicalLineMomentTest T)
local notation "Slice[" T "]" => AdaptedDirectionSlice T

local instance overlapFirstMomentKernelGroup : AddCommGroup ↥Ker[P] := (Ker[P]).addCommGroup
local instance overlapSecondMomentKernelGroup : AddCommGroup ↥Ker[Q] := (Ker[Q]).addCommGroup
local instance overlapFirstTestKernelGroup : AddCommGroup ↥Img[P] := (Img[P]).addCommGroup
local instance overlapSecondTestKernelGroup : AddCommGroup ↥Img[Q] := (Img[Q]).addCommGroup
local instance overlapFirstFramedDirectionsGroup : AddCommGroup (FramedDirections P) :=
  inferInstanceAs (AddCommGroup (↥Ker[P] × Vec))
local instance overlapSecondFramedDirectionsGroup : AddCommGroup (FramedDirections Q) :=
  inferInstanceAs (AddCommGroup (↥Ker[Q] × Vec))
local instance overlapFirstSliceGroup : AddCommGroup ↥Slice[P] := (Slice[P]).addCommGroup
local instance overlapSecondSliceGroup : AddCommGroup ↥Slice[Q] := (Slice[Q]).addCommGroup

variable {p k i : ℕ}

variable (hLarge : Big[P] = Big[Q]) (hSmall : Small[P] = Small[Q])


end QtSelection.Geometry.NestedCommutator
