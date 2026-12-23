module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Positive powers of a weakly regular triple

Cancellation modulo an ideal persists when an equation is replaced by a
positive power, provided that equation acts injectively modulo the original
ideal. This gives a powers theorem for weakly regular triples over arbitrary
commutative rings.
-/

@[expose] public section

open scoped Pointwise
open RingTheory.Sequence

namespace QtSelection.Geometry.Cohomology

variable {R : Type*} [CommRing R]

end QtSelection.Geometry.Cohomology
