import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.LengthThreeExceptionalDescent
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedFiniteLocus
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedLengthTwoProjection

/-!
# Dimension of the exceptional target in larger length three
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

local notation "h₃" => Nat.succ_pos 2
local notation "X" => isospectralHilbertScheme K h₃
local notation "U" => orderedNestedLengthThreeFiniteOpen K
local notation "g" => orderedNestedFirstToLarge K 1

/-- The final point of an ordered length-three family outside the finite
open has residual socle of dimension two. -/
theorem lengthThree_residualSocle_finrank_two_of_outside_finiteOpen
    {L : Type u} [Field L] [Algebra K L] (x : Spec (CommRingCat.of L) ⟶ X)
    (q : Spec (CommRingCat.of L)) (hx : x q ∉ U)
    (G : AffineFamily PlaneVar L 3) (c : PlaneVar → L)
    (h : x ≫ isospectralToResidualAmbient K 2 =
      fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap K L 2 ≫
        (nestedHilbertResidualAmbientIsoPlane K 2).hom) :
    Module.finrank L (residualPointSocle G c) = 2 := by
  have hUpper := planeFamily_residualPointSocle_finrank_lt G c (by decide : 1 < 3)
  suffices hLower : ¬ Module.finrank L (residualPointSocle G c) ≤ 1 by omega
  intro hRank
  let e := orderedNestedFirstFiberIso_fixedResidual K 1 x G c h
  have : Surjective g := orderedNestedFirstToLarge_surjective K 1
  have : Surjective (pullback.fst x g) := inferInstance
  obtain ⟨y, _⟩ := (pullback.fst x g).surjective q
  have : Nonempty (fixedNestedResidualFiber G c) := ⟨e.hom y⟩
  have : IsIso (fixedNestedResidualFiberToBase G c) :=
    fixedNestedResidualFiberToBase_isIso_of_finrank_le_one G c hRank
  have hProjection := orderedNestedFirstFiberIso_fixedResidual_hom_comp_toBase K 1 x G c h
  have : IsIso (pullback.fst x g) := by
    rw [← hProjection]
    infer_instance
  have : Finite (pullback x g : Scheme.{u}) :=
    Finite.of_injective (pullback.fst x g) (pullback.fst x g).homeomorph.injective
  exact hx (mem_properFiniteFiberOpen_of_finite_fieldFiber g x q)

omit [IsAlgClosed K] in
private theorem lengthThree_toHilbert_eq_of_fixedResidual
    {L : Type u} [Field L] [Algebra K L] (x : Spec (CommRingCat.of L) ⟶ X)
    (G : AffineFamily PlaneVar L 3) (c : PlaneVar → L)
    (h : x ≫ isospectralToResidualAmbient K 2 =
      fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap K L 2 ≫
        (nestedHilbertResidualAmbientIsoPlane K 2).hom) :
    x ≫ isospectralToHilbert K h₃ = familyToFerrers (S := K) h₃ G := by
  let a := isospectralToResidualAmbient K 2
  let r := nestedHilbertResidualAmbientIsoPlane K 2
  let t := fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap K L 2
  calc
    _ = (x ≫ a) ≫ pullback.fst _ _ :=
      ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) (isospectralToResidualAmbient_fst K 2))).symm
    _ = (t ≫ r.hom) ≫ pullback.fst _ _ := by
      rw [show x ≫ a = t ≫ r.hom from h.trans (Category.assoc _ _ _).symm]
    _ = t ≫ pullback.fst _ _ := by
      rw [Category.assoc, nestedHilbertResidualAmbientIsoPlane_hom_fst]
    _ = _ := (Category.assoc _ _ _).trans (fixedNestedResidualTarget_coefficient_fst K 2 G c)

/-- The exceptional closed subset on the target of the length-three
ordered nested projection has dimension at most two. -/
theorem orderedNestedLengthThreeExceptionalTarget_topologicalKrullDim_le :
    topologicalKrullDim ((U : Set X)ᶜ : Set X) ≤ 2 := by
  let C : TopologicalSpace.Closeds X := ⟨(U : Set X)ᶜ, (U).isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  have hi : Set.range i = C := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let f := i ≫ isospectralToHilbert K h₃
  let π := ferrersToBase K h₃
  have : IsFinite f := by dsimp only [f, i]; infer_instance
  have : LocallyOfFiniteType π := by dsimp only [π]; infer_instance
  have hDim : topologicalKrullDim I.subscheme ≤ (2 : ℕ) := by
    apply Punctual.topologicalKrullDim_le_of_finite_fieldPoint_descent f π 2
    intro L _ _ _ y hy
    let x := y ≫ i
    have hx : x ≫ isospectralToBase K h₃ = Spec.algebraMap K L := by
      change x ≫ isospectralToHilbert K h₃ ≫ π = _
      simpa only [Category.assoc, x, f] using hy
    let q : Spec (CommRingCat.of L) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L)
    have hq : x q ∉ U := by
      have hw : i (y q) ∈ Set.range i := ⟨y q, rfl⟩
      rw [hi] at hw
      exact hw
    obtain ⟨G, c, h⟩ := exists_fixedNestedResidualTarget_of_isospectralPoint K 2 x hx
    have hW := lengthThree_residualSocle_finrank_two_of_outside_finiteOpen K x q hq G c h
    obtain ⟨E, hE, G₀, hG⟩ := exists_lengthThree_residualSocle_fieldOfDefinition (K := K) G c hW
    refine ⟨E, familyToFerrers (S := K) h₃ G₀, hE, ?_⟩
    have hNat := familyToFerrers_natural (S := K) h₃ G₀ E.val
    change familyToFerrers (S := K) h₃ (G₀.baseChange (algebraMap E L)) =
      Spec.algebraMap E L ≫ familyToFerrers (S := K) h₃ G₀ at hNat
    rw [hG] at hNat
    exact hNat.symm.trans ((lengthThree_toHilbert_eq_of_fixedResidual K x G c h).symm.trans
      (Category.assoc _ _ _))
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorph
  change topologicalKrullDim (C : Set X) ≤ _
  rw [← hi, ← e.isHomeomorph.topologicalKrullDim_eq e]
  exact hDim

end QtSelection.Geometry.MonomialChart.Atlas
