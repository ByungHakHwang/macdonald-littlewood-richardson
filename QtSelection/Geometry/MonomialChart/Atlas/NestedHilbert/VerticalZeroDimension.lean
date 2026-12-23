import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroFieldData
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroDistinct
import QtSelection.Geometry.Punctual.NestedAxisSupportField

/-!
# Dimension of the vertical zero locus of the actual ordered nested scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open CycleForm Punctual

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

theorem orderedNestedVerticalZero_topologicalKrullDim_le_of_punctual
    (hP : ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L] {d : ℕ}
      (F : AffineFamily PlaneVar L d) (G : AffineFamily PlaneVar L (d + 1)),
      G.ideal ≤ F.ideal → ∀ c : L × L,
      planeFamilyForm G = cyclePolynomial (Multiset.replicate (d + 1) c) →
      ∃ (R : CommAlgCat.{u} K), Algebra.FiniteType K R ∧ ringKrullDim R ≤ (d : ℕ) ∧
      ∃ f : R →ₐ[K] L, ∀ E : IntermediateField K L,
        Set.range f ⊆ E → c.1 ∈ E → c.2 ∈ E → F.IsDefinedOver E ∧ G.IsDefinedOver E) :
    topologicalKrullDim (orderedNestedVerticalZero K k) ≤ ((k + 1) + 1 : ℕ) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : Infinite K := Infinite.of_injective (fun j : ℕ ↦ (j : K)) Nat.cast_injective
  apply topologicalKrullDim_le_of_finite_fieldPoint_descent (orderedNestedVerticalZeroToAmbient K k)
    (orderedNestedVerticalZeroAmbientToBase K k) ((k + 1) + 1)
  intro L _ _ _ z hz
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨F, G, p, q, hF, hG, hI, hFormF, hFormG, hp, hq⟩ :=
    exists_orderedNestedVerticalZero_fieldData K k z hz
  obtain ⟨E, hE, ⟨F₀, hEF⟩, ⟨G₀, hEG⟩⟩ :=
    exists_nestedAxisOrderedSupport_fieldOfDefinition_of_punctual (hP L) F G p q hI hFormF hFormG hp hq
  let h₁ : 0 < k + 1 := Nat.succ_pos k
  let h₂ : 0 < (k + 1) + 1 := Nat.succ_pos (k + 1)
  let a := familyToFerrers (S := K) h₁ F₀
  let b := familyToFerrers (S := K) h₂ G₀
  let y : Spec (CommRingCat.of E) ⟶ nestedHilbertAmbient K (k + 1) ((k + 1) + 1) :=
    pullback.lift a b ((familyToFerrers_over_base h₁ F₀).trans (familyToFerrers_over_base h₂ G₀).symm)
  have hTrdeg : Algebra.trdeg K E ≤ ((k + 1 + 1 : ℕ) : Cardinal) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hE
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
