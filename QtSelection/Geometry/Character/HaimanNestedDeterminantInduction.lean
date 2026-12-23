import QtSelection.Geometry.Character.HaimanFerrersProjectiveDeterminantDual

/-!
# The local Haiman induction from the equivariant nested determinant comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

namespace QtSelection.Geometry.Character

open Canonical Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

section

set_option maxHeartbeats 1800000

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

/-- The native ordinary nested comparison and its equivariance imply the
maximal-local Ext criterion of the simultaneous length induction. -/
theorem orderedNestedLocalDualComparison_of_determinant
    (hCompare : ∀ (k : ℕ), 2 ≤ k →
      ∀ [Flat (isospectralToHilbert K (Nat.succ_pos k))],
      (∀ j ≤ k + 1, punctualOrderedFiberSocleOneAt K j) →
      ∃ e : orderedNestedTwistedDualSheaf K k ≅ orderedNestedLargerDeterminantDirectImage K k,
        ∀ c : Γ(orderedNestedFirstScheme K k, ⊤), orderedNestedTwistedDualScalar K (k := k) c ≫ e.hom =
          e.hom ≫ (Scheme.Modules.pushforward (orderedNestedFirstToNested K k)).map
            (schemeModuleGlobalScalar ((Scheme.Modules.pullback
              (orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1)))).obj
              (hilbertTautologicalDeterminantDualSheaf K (k + 2))) c)) :
    OrderedNestedLocalDualComparison K := by
  intro k hk hFlat hSocle h
  let : Flat (isospectralToHilbert K (Nat.succ_pos k)) := hFlat k le_rfl
  obtain ⟨e, he⟩ := hCompare k hk hSocle
  have hLocal (E : FerrersIndex.{u} (k + 2)) (p : Ideal (CoordinateRing K (ferrersWords E))) [p.IsMaximal] :
      let A := CoordinateRing K (ferrersWords E)
      let B := reducedOrderedChartRing K E
      let T := Localization.AtPrime p
      (∀ n : ℕ, 0 < n → Subsingleton (Ext (primeTensorAlgebraModule A B p) (ModuleCat.of T T) n)) ∧
        HasEquivariantTensorExtZero A B p := by
    exact haimanFerrersLocalTensorDual_of_projectiveTop K E p h
      (haimanFerrersEquivariantTopDual_of_nestedDeterminant K E p h e he)
  exact isospectralLocalDualLineAtLength_of_tensorDual K
    (fun E p _ n ↦ (hLocal E p).1 (n + 1) (Nat.succ_pos n))
    (fun E p _ ↦ (hLocal E p).2)

end

end QtSelection.Geometry.Character
