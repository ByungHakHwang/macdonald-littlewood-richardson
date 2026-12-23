/-
Adapted from AxiomMath/Stacks at commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Upstream path: StacksFrontier/Algebra/Category/Grp/HasProducts.lean.
Released under the upstream Apache-2.0 license. See QtSelection/Upstream/Stacks/NOTICE.md.
-/
module

public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Products of abelian groups indexed by a smaller universe

The category `AddCommGrpCat.{u}` of abelian groups has the products indexed by every type in a
universe `v` with `UnivLE.{v, u}`: each such index type is `u`-small, so
`AddCommGrpCat.hasLimitsOfShape` applies.

## Main results

* `AddCommGrpCat.hasProducts`: the instance `HasProducts.{v} AddCommGrpCat.{u}` under
  `UnivLE.{v, u}`.

-/

@[expose] public section

open CategoryTheory Limits

universe v u

namespace AddCommGrpCat

/-- Abelian groups in a universe `u` have the products indexed by every type in a universe
`v ≤ u`.  -/
instance hasProducts [UnivLE.{v, u}] : HasProducts.{v} AddCommGrpCat.{u} := by
  intro J
  let : Small.{u} J := UnivLE.small J
  infer_instance

end AddCommGrpCat
