import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphClosureKernel

/-!
# The separated-block isomorphism of union-graph closures
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] (n m n' m' : ℕ)

local notation "L" => unionGraphLengths n m
local notation "R" => unionGraphLengths n' m'
local notation "V" => separatedHilbertToTwoTriples K L R
local notation "M" => separatedUnionGraphAmbient K n m n' m'
local notation "G" => hilbertUnionGraphMap K (n + n') (m + m')

private def closedImmersionIsoOfKernelEq {X Y Z : Scheme.{u}}
    (a : X ⟶ Z) (b : Y ⟶ Z) [IsClosedImmersion a] [IsClosedImmersion b]
    (h : a.ker = b.ker) : X ≅ Y where
  hom := IsClosedImmersion.lift b a h.ge
  inv := IsClosedImmersion.lift a b h.le
  hom_inv_id := by
    apply (cancel_mono a).mp
    rw [Category.assoc, IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono b).mp
    rw [Category.assoc, IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac, Category.id_comp]

private theorem closedImmersionIsoOfKernelEq_fac {X Y Z : Scheme.{u}}
    (a : X ⟶ Z) (b : Y ⟶ Z) [IsClosedImmersion a] [IsClosedImmersion b]
    (h : a.ker = b.ker) : (closedImmersionIsoOfKernelEq a b h).hom ≫ b = a :=
  IsClosedImmersion.lift_fac _ _ _

private abbrev totalClosureInclusion :
    separatedTotalGraphClosure K n m n' m' ⟶
      (separatedHilbertTriplesOpen K L R : Scheme) :=
  pullback.fst M (G).imageι

private abbrev blockClosureInclusion :
    separatedBlockGraphClosure K n m n' m' ⟶
      (separatedHilbertTriplesOpen K L R : Scheme) :=
  pullback.fst V (hilbertUnionGraphClosureProductι K n m n' m')

/-- Over a field, the total union-graph closure pulled back to the
separation open is the product of the two block closures on that open. -/
def separatedUnionGraphClosureIso :
    @CategoryTheory.Iso Scheme.{u} _ (separatedTotalGraphClosure K n m n' m')
      (separatedBlockGraphClosure K n m n' m') :=
  closedImmersionIsoOfKernelEq (totalClosureInclusion K n m n' m')
    (blockClosureInclusion K n m n' m') (separatedUnionGraphClosureKer_eq K n m n' m')

@[reassoc (attr := simp)]
theorem separatedUnionGraphClosureIso_hom_fst :
    (separatedUnionGraphClosureIso K n m n' m').hom ≫ blockClosureInclusion K n m n' m' =
      totalClosureInclusion K n m n' m' :=
  closedImmersionIsoOfKernelEq_fac _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
