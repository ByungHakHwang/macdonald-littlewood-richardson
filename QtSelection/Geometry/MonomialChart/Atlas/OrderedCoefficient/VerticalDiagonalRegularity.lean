import QtSelection.Geometry.Polygraph.IsospectralAxisFromFlat

/-!
# Regularity along the common vertical-coordinate locus

For the nested-Hilbert comparison, the relevant closed locus has all
vertical coordinates equal. Its equations can be taken to be the
differences from the last coordinate.
-/

noncomputable section

open MvPolynomial RingTheory.Sequence

namespace QtSelection.Geometry.Column

variable (K : Type*) [CommRing K] (n : ℕ)

local notation "V" => MvPolynomial (Fin (n + 1)) K

private def shiftLastCoordinate (subtract : Bool) : Fin (n + 1) → V :=
  Fin.lastCases (X (Fin.last n)) fun i ↦
    if subtract then X i.castSucc - X (Fin.last n) else X i.castSucc + X (Fin.last n)

private def differenceCoordinates : V ≃ₐ[K] V :=
  AlgEquiv.ofAlgHom (aeval (shiftLastCoordinate K n true)) (aeval (shiftLastCoordinate K n false))
    (by
      apply algHom_ext
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [shiftLastCoordinate]
      · simp [shiftLastCoordinate])
    (by
      apply algHom_ext
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [shiftLastCoordinate]
      · simp [shiftLastCoordinate])

private theorem differenceCoordinates_castSucc_X (i : Fin n) :
    differenceCoordinates K n (X i.castSucc) = X i.castSucc - X (Fin.last n) := by
  change aeval (shiftLastCoordinate K n true) (X i.castSucc) = _
  simp [shiftLastCoordinate]

/-- Differences from the last coordinate are weakly regular throughout the
polynomial ring, by an invertible change of coordinates. -/
theorem mvPolynomial_X_sub_last_isWeaklyRegular :
    IsWeaklyRegular V (List.ofFn (fun i : Fin n ↦ X (R := K) i.castSucc - X (Fin.last n))) := by
  let xs : List V := List.ofFn (fun i : Fin n ↦ X i.castSucc)
  let e := differenceCoordinates K n
  have h := mvPolynomial_X_isWeaklyRegular K (n + 1)
  rw [List.ofFn_succ_last] at h
  have hxs := ((isWeaklyRegular_append_iff V xs [X (Fin.last n)]).mp h).1
  have hpair : List.Forall₂ (fun r s : V ↦ ∀ p, e (r • p) = s • e p) xs (xs.map e) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ p ↦ map_mul e r p)
  have hmap := (AddEquiv.isWeaklyRegular_congr (e := e.toRingEquiv.toAddEquiv) hpair).mp hxs
  have he : e ∘ (fun i : Fin n ↦ X i.castSucc) =
      fun i : Fin n ↦ X i.castSucc - X (Fin.last n) :=
    funext (differenceCoordinates_castSucc_X K n)
  dsimp only [xs] at hmap
  rwa [List.map_ofFn, he] at hmap

end QtSelection.Geometry.Column

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} (n + 1))

local notation "V" => MvPolynomial (Fin (n + 1)) K
local notation "A" => reducedOrderedChartRing K D

attribute [local instance] reducedOrderedChartVerticalAlgebra

/-- The difference between the indicated vertical coordinate and the last one. -/
def orderedChartVerticalDifference (i : Fin n) : A :=
  orderedChartAxisEquation K D true i.castSucc - orderedChartAxisEquation K D true (Fin.last n)

/-- Difference equations for the common vertical-coordinate locus are
regular in every stalk on that locus under vertical chart flatness. -/
theorem orderedChartVerticalDifference_isRegular_atPrime_of_flat [Module.Flat V A]
    (P : Ideal A) [P.IsPrime] (hP : ∀ i, orderedChartVerticalDifference K D i ∈ P) :
    IsRegular (Localization.AtPrime P) ((List.ofFn (orderedChartVerticalDifference K D)).map
      (algebraMap A (Localization.AtPrime P))) := by
  have hreg := (Column.mvPolynomial_X_sub_last_isWeaklyRegular K n).of_flat (S := A)
  have he : (algebraMap V A) ∘ (fun i : Fin n ↦ X i.castSucc - X (Fin.last n)) =
      orderedChartVerticalDifference K D := by
    funext i
    change algebraMap V A (X i.castSucc - X (Fin.last n)) = _
    rw [map_sub, reducedOrderedChartVertical_algebraMap_X, reducedOrderedChartVertical_algebraMap_X]
    rfl
  rw [List.map_ofFn, he] at hreg
  exact hreg.isRegular_of_isLocalization_of_mem (Localization.AtPrime P) P (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hP i)

end QtSelection.Geometry.MonomialChart.Atlas
