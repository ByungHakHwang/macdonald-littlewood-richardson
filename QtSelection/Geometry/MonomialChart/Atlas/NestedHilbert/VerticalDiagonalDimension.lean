import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonalFieldData
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonalFieldDescent

/-!
# Dimension of the ordered nested vertical diagonal
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

/-- The source diagonal has dimension at most the larger flag length plus
one, allowing the common vertical coordinate to vary. -/
theorem orderedNestedVerticalDiagonal_topologicalKrullDim_le :
    topologicalKrullDim (orderedNestedVerticalDiagonal K k) ≤ ((k + 3 : ℕ) : WithBot ℕ∞) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : Infinite K := Infinite.of_injective (fun j : ℕ ↦ (j : K)) Nat.cast_injective
  apply Punctual.topologicalKrullDim_le_of_finite_fieldPoint_descent
    (orderedNestedVerticalDiagonalToAmbient K k) (orderedNestedVerticalZeroAmbientToBase K k) (k + 3)
  intro L _ _ _ z hz
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨F, G, p, q, v, hF, hG, hI, hFormF, hFormG, hp, hq⟩ :=
    exists_orderedNestedVerticalDiagonal_fieldData K k z hz
  obtain ⟨E, hE, ⟨F₀, hEF⟩, ⟨G₀, hEG⟩⟩ :=
    exists_nestedVerticalDiagonalOrderedSupport_fieldOfDefinition (K := K) F G p q v hI hFormF hFormG hp hq
  let h₁ : 0 < k + 1 := Nat.succ_pos k
  let h₂ : 0 < (k + 1) + 1 := Nat.succ_pos (k + 1)
  let a := familyToFerrers (S := K) h₁ F₀
  let b := familyToFerrers (S := K) h₂ G₀
  let y : Spec (CommRingCat.of E) ⟶ nestedHilbertAmbient K (k + 1) ((k + 1) + 1) :=
    pullback.lift a b ((familyToFerrers_over_base h₁ F₀).trans (familyToFerrers_over_base h₂ G₀).symm)
  have hTrdeg : Algebra.trdeg K E ≤ ((k + 1 + 2 : ℕ) : Cardinal) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hE
  refine ⟨E, y, hTrdeg, ?_⟩
  apply pullback.hom_ext
  · have ha := familyToFerrers_natural (S := K) h₁ F₀ E.val
    change familyToFerrers (S := K) h₁ (F₀.baseChange (algebraMap E L)) =
      Spec.algebraMap E L ≫ a at ha
    rw [hEF] at ha
    exact (Category.assoc _ _ _).trans ((congrArg (Spec.algebraMap E L ≫ ·)
      (pullback.lift_fst a b _)).trans (ha.symm.trans hF))
  · have hb := familyToFerrers_natural (S := K) h₂ G₀ E.val
    change familyToFerrers (S := K) h₂ (G₀.baseChange (algebraMap E L)) =
      Spec.algebraMap E L ≫ b at hb
    rw [hEG] at hb
    exact (Category.assoc _ _ _).trans ((congrArg (Spec.algebraMap E L ≫ ·)
      (pullback.lift_snd a b _)).trans (hb.symm.trans hG))

end QtSelection.Geometry.MonomialChart.Atlas
