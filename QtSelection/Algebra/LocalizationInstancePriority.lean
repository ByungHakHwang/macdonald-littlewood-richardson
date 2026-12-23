import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# One instance path for the semiring of a localization

Mathlib gives a localization of a commutative ring its semiring structure in several ways:
through its commutative ring structure, through `OreLocalization`, and through `LocalizedModule`.
The structures are equal by definition, but the comparison is expensive for the kernel. General
theorems use the commutative ring structure. The lower priorities below select the same path when a
theorem is used at a localization.
-/

attribute [instance 50] OreLocalization.instCommSemiring OreLocalization.instSemiring
  OreLocalization.instRing LocalizedModule.instCommSemiring LocalizedModule.instSemiring
  LocalizedModule.instRing LocalizedModule.instCommRing LocalizedModule.algebra'
