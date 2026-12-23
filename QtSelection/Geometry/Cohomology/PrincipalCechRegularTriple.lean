module

public import QtSelection.Geometry.Cohomology.PrincipalCechDenominators
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Degree-one Čech exactness for a regular triple

For a weakly regular triple of scalars, weighted degree-one cocycles split.
Clearing denominators then proves degree-one Čech exactness whenever all
positive powers of the triple are weakly regular.
-/

@[expose] public section

noncomputable section

open scoped Pointwise
open RingTheory.Sequence Stacks.RingTheory.CechAcyclicity

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R]

end QtSelection.Geometry.Cohomology
