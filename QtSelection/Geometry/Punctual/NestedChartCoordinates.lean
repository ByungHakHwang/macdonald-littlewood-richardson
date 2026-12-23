import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartPointEquiv

/-!
# The two chart projections in compatible nested matrix coordinates
-/

noncomputable section

namespace QtSelection.Geometry.Punctual

open MonomialChart MonomialChart.Atlas MonomialChart.Representable NestedCommutator

universe u

variable (K : Type u) [CommRing K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)

def nestedLargerChartHom : CoordinateRing K (ferrersWords E) →ₐ[K] nestedChartRing K D E :=
  (nestedChartQuotient K D E).comp (Algebra.TensorProduct.includeRight (R := K))

def nestedSmallerChartHom : CoordinateRing K (ferrersWords D) →ₐ[K] nestedChartRing K D E :=
  (nestedChartQuotient K D E).comp (Algebra.TensorProduct.includeLeft (R := K))

theorem adaptedNestedChartPoint_larger {Q : Type u} [CommRing Q] [Algebra K Q]
    (hn : 0 < n) (hm : 0 < m)
    (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin m))
    (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
    (f : nestedChartRing K D E →ₐ[K] Q) :
    ((adaptedNestedChartPointEquiv K D E ix hs hn hm) f).largerPoint =
      (pointOfHom (f.comp (nestedLargerChartHom K D E))).reindex ix.symm
        (fun l ↦ congrArg (ferrersWords E) (ix.apply_symm_apply l)) := by
  unfold adaptedNestedChartPointEquiv
  simp only [Equiv.trans_apply]
  change (adaptedNestedPointEquiv (adaptedNestedPointEquiv.symm _)).val.1 = _
  rw [Equiv.apply_symm_apply]
  change (pointOfHom ((f.comp (nestedChartQuotient K D E)).comp
    (Algebra.TensorProduct.includeRight (R := K)))).reindex ix.symm
    (fun l ↦ congrArg (ferrersWords E) (ix.apply_symm_apply l)) = _
  rw [AlgHom.comp_assoc]
  rfl

end QtSelection.Geometry.Punctual
