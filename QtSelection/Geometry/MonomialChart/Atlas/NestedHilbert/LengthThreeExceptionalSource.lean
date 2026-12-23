import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeExceptionalTarget
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroFieldData

/-!
# The length-three exceptional inverse image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u


variable (K : Type u) [Field K] [Algebra ℚ K]

local notation "Y" => orderedNestedFirstScheme K 1
local notation "g" => orderedNestedFirstToLarge K 1
local notation "U" => orderedNestedLengthThreeFiniteOpen K
local notation "V" => (g ⁻¹ᵁ U)
local notation "H" => nestedHilbertAmbient K 2 3
local notation "π" => orderedNestedVerticalZeroAmbientToBase K 1
local notation "h₂" => Nat.succ_pos 1
local notation "h₃" => Nat.succ_pos 2

/-- The inverse image of the complement of the finite-fibre open. -/
def orderedNestedLengthThreeExceptionalSourceClosed : TopologicalSpace.Closeds Y :=
  ⟨(V : Set Y)ᶜ, (V).isOpen.isClosed_compl⟩

local notation "C" => orderedNestedLengthThreeExceptionalSourceClosed K
local notation "J" => Scheme.IdealSheafData.vanishingIdeal C
local notation "Z" => Scheme.IdealSheafData.subscheme J
local notation "i" => Scheme.IdealSheafData.subschemeι J
local notation "a" => orderedNestedFirstToAmbient K 1
local notation "φ" => (i ≫ a)

private theorem range_exceptionalSource :
    Set.range i = (C : Set Y) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]

variable [IsAlgClosed K]

private theorem exceptionalSource_scheme_topologicalKrullDim_le :
    topologicalKrullDim Z ≤ (3 : WithBot ℕ∞) := by
  let hCharZero : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let hInfinite : Infinite K := Infinite.of_injective (fun j : ℕ ↦ (j : K)) Nat.cast_injective
  apply Punctual.topologicalKrullDim_le_of_finite_fieldPoint_descent φ π 3
  intro L _ _ _ z hz
  let t := z ≫ i
  let x := t ≫ g
  have ht : (t ≫ a) ≫ π = Spec.algebraMap K L := by simpa only [t, Category.assoc] using hz
  obtain ⟨F, G, _, _, hF, hG, hFG, _, _, _⟩ := exists_orderedNestedFirst_fieldData K 1 t ht
  have hLarge : x ≫ isospectralToHilbert K h₃ = familyToFerrers (S := K) h₃ G := by
    simpa only [x, Category.assoc, orderedNestedFirstToLarge_toHilbert, nestedHilbertSecondProjection]
      using hG.symm
  have hx : x ≫ isospectralToBase K h₃ = Spec.algebraMap K L := by
    change x ≫ isospectralToHilbert K h₃ ≫ ferrersToBase K h₃ = _
    rw [← Category.assoc, hLarge]
    exact familyToFerrers_over_base h₃ G
  obtain ⟨G', c, hRes⟩ := exists_fixedNestedResidualTarget_of_isospectralPoint K 2 x hx
  let q : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
  have hNot : x q ∉ U := by
    have htq : t q ∈ Set.range i := ⟨z q, rfl⟩
    rw [range_exceptionalSource K] at htq
    exact htq
  have hW := lengthThree_residualSocle_finrank_two_of_outside_finiteOpen K x q hNot G' c hRes
  have hFamG' : x ≫ isospectralToHilbert K h₃ = familyToFerrers (S := K) h₃ G' := by
    let tRes := fixedNestedResidualTarget G' c ≫ nestedResidualAmbientCoefficientMap K L 2
    let e := nestedHilbertResidualAmbientIsoPlane K 2
    calc
      _ = (x ≫ isospectralToResidualAmbient K 2) ≫ pullback.fst _ _ :=
        ((Category.assoc _ _ _).trans
          (congrArg (x ≫ ·) (isospectralToResidualAmbient_fst K 2))).symm
      _ = (tRes ≫ e.hom) ≫ pullback.fst _ _ :=
        congrArg (· ≫ pullback.fst _ _) (hRes.trans (Category.assoc _ _ _).symm)
      _ = tRes ≫ pullback.fst _ _ := by
        rw [Category.assoc, nestedHilbertResidualAmbientIsoPlane_hom_fst]
      _ = _ := (Category.assoc _ _ _).trans (fixedNestedResidualTarget_coefficient_fst K 2 G' c)
  have hEq : G' = G := familyToFerrers_injective (S := K) h₃ (hFamG'.symm.trans hLarge)
  rw [hEq] at hW
  obtain ⟨E, hE, ⟨F₀, hEF⟩, ⟨G₀, hEG⟩⟩ :=
    exists_lengthThree_residualFlag_fieldOfDefinition (K := K) F G c hFG hW
  let a₀ := familyToFerrers (S := K) h₂ F₀
  let b₀ := familyToFerrers (S := K) h₃ G₀
  let y : Spec (CommRingCat.of E) ⟶ H :=
    pullback.lift a₀ b₀ ((familyToFerrers_over_base h₂ F₀).trans (familyToFerrers_over_base h₃ G₀).symm)
  refine ⟨E, y, by simpa only [Nat.cast_ofNat] using hE, ?_⟩
  apply pullback.hom_ext
  · have ha := familyToFerrers_natural (S := K) h₂ F₀ E.val
    change familyToFerrers (S := K) h₂ (F₀.baseChange (algebraMap E L)) =
      Spec.algebraMap E L ≫ a₀ at ha
    rw [hEF] at ha
    have hA : (Spec.algebraMap E L ≫ y) ≫ pullback.fst (hilbertToBase K 2) (hilbertToBase K 3) =
        (t ≫ a) ≫ pullback.fst (hilbertToBase K 2) (hilbertToBase K 3) :=
      (Category.assoc _ _ _).trans
        ((congrArg (Spec.algebraMap E L ≫ ·) (pullback.lift_fst a₀ b₀ _)).trans (ha.symm.trans hF))
    simpa only [t, Category.assoc] using hA
  · have hb := familyToFerrers_natural (S := K) h₃ G₀ E.val
    change familyToFerrers (S := K) h₃ (G₀.baseChange (algebraMap E L)) =
      Spec.algebraMap E L ≫ b₀ at hb
    rw [hEG] at hb
    have hB : (Spec.algebraMap E L ≫ y) ≫ pullback.snd (hilbertToBase K 2) (hilbertToBase K 3) =
        (t ≫ a) ≫ pullback.snd (hilbertToBase K 2) (hilbertToBase K 3) :=
      (Category.assoc _ _ _).trans
        ((congrArg (Spec.algebraMap E L ≫ ·) (pullback.lift_snd a₀ b₀ _)).trans (hb.symm.trans hG))
    simpa only [t, Category.assoc] using hB

/-- The exceptional inverse image has dimension at most three. -/
theorem orderedNestedLengthThreeExceptionalSourceClosed_topologicalKrullDim_le :
    topologicalKrullDim (C : Set Y) ≤ (3 : WithBot ℕ∞) := by
  rw [← range_exceptionalSource K]
  exact ((i).isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq).symm.trans_le
    (exceptionalSource_scheme_topologicalKrullDim_le K)

end QtSelection.Geometry.MonomialChart.Atlas
