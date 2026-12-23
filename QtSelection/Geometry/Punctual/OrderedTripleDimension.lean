import QtSelection.Geometry.Punctual.OrderedTripleSupportField
import QtSelection.Geometry.Punctual.FinitePointDescentDimension

/-!
# The upper dimension bound for the ordered union triple
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open OrderedSupport Punctual

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The coefficient-base morphism of the ambient Hilbert triple. -/
abbrev unionGraphAmbientToBase : unionGraphAmbient K hn hm h ⟶ Spec (CommRingCat.of K) :=
  pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) ≫ ferrersToBase K h

instance unionGraphAmbientToBase_locallyOfFiniteType :
    LocallyOfFiniteType (unionGraphAmbientToBase K hn hm h) := by
  let hInput : LocallyOfFiniteType (inputPairToBase K hn hm) := by
    unfold inputPairToBase
    infer_instance
  unfold unionGraphAmbientToBase
  infer_instance

/-- The actual ordered union triple has dimension at most twice the total
length. Its finite projection is controlled by the support field bound. -/
theorem orderedUnionTriple_topologicalKrullDim_le :
    topologicalKrullDim (orderedUnionTriple K hn hm h) ≤ (2 * (n + m) : ℕ) := by
  classical
  apply topologicalKrullDim_le_of_finite_fieldPoint_descent
    (orderedUnionTripleToAmbient K hn hm h) (unionGraphAmbientToBase K hn hm h) (2 * (n + m))
  intro L _ _ _ z hz
  have hz' : z ≫ orderedUnionTripleToBase K hn hm h = Spec.algebraMap K L := by
    rwa [Category.assoc, unionGraphAmbientToBase,
      orderedUnionTripleToAmbient_comp_output_toBase] at hz
  obtain ⟨E, y, p, q, hTrdeg, hy, _, _⟩ := exists_orderedUnionTriple_fieldDescent hn hm h z hz'
  refine ⟨E, y, hTrdeg.trans ?_, hy⟩
  exact_mod_cast (ordered_dimensionBudget_le p q)

end

end QtSelection.Geometry.MonomialChart.Atlas
