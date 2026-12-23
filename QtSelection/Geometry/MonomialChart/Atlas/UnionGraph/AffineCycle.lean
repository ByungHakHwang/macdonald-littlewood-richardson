import QtSelection.Geometry.MonomialChart.Atlas.AffinePoint
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Cycle

/-!
# Conservation of the cycle on affine disjoint unions

Restriction to a common principal open gives compatible Ferrers bases for
the two input families and the union. The chart coefficient identity then
descends to an equality of scheme morphisms on the arbitrary affine base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]

local instance (priority := low) affineCycleAwayAlgebra (r : R) :
    Algebra S (Localization.Away r) :=
  ((algebraMap R (Localization.Away r)).comp (algebraMap S R)).toAlgebra

private abbrev principalFamily {n : ℕ} (F : AffineFamily PlaneVar R n) (r : R) :=
  F.baseChange (algebraMap R (Localization.Away r))

private theorem principalBasis_mul_left {n : ℕ} {F : AffineFamily PlaneVar R n}
    {D : FerrersIndex.{u} n} {r : R} (s : R)
    (h : HasMonomialBasis (ferrersWords D) (principalFamily F r).ideal) :
    HasMonomialBasis (ferrersWords D) (principalFamily F (r * s)).ideal := by
  have hh := (principalFamily F r).hasMonomialBasis_baseChange
    (firstPrincipalRestriction r s) (ferrersWords D) h
  rwa [F.baseChange_comp, firstPrincipalRestriction_comp] at hh

private theorem principalBasis_mul_right {n : ℕ} {F : AffineFamily PlaneVar R n}
    {D : FerrersIndex.{u} n} (r : R) {s : R}
    (h : HasMonomialBasis (ferrersWords D) (principalFamily F s).ideal) :
    HasMonomialBasis (ferrersWords D) (principalFamily F (r * s)).ideal := by
  have hh := (principalFamily F s).hasMonomialBasis_baseChange
    (secondPrincipalRestriction r s) (ferrersWords D) h
  rwa [F.baseChange_comp, secondPrincipalRestriction_comp] at hh

private theorem exists_common_principal_bases_three {n m k : ℕ}
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R k) (p : PrimeSpectrum R) :
    ∃ (r : R) (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (K : FerrersIndex.{u} k),
      r ∉ p.asIdeal ∧
      HasMonomialBasis (ferrersWords D) (principalFamily F r).ideal ∧
      HasMonomialBasis (ferrersWords E) (principalFamily G r).ideal ∧
      HasMonomialBasis (ferrersWords K) (principalFamily H r).ideal := by
  obtain ⟨d, hd, r, hr, hF⟩ := F.exists_away_ferrers_basis p
  obtain ⟨e, he, s, hs, hG⟩ := G.exists_away_ferrers_basis p
  obtain ⟨k, hk, t, ht, hH⟩ := H.exists_away_ferrers_basis p
  let D : FerrersIndex.{u} n := ⟨⟨d, hd⟩⟩
  let E : FerrersIndex.{u} m := ⟨⟨e, he⟩⟩
  let K : FerrersIndex.{u} _ := ⟨⟨k, hk⟩⟩
  refine ⟨(r * s) * t, D, E, K, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ (p.isPrime.mem_or_mem h).elim
      (fun h' ↦ (p.isPrime.mem_or_mem h').elim hr hs) ht
  · exact principalBasis_mul_left t (principalBasis_mul_left s (hasMonomialBasis_ferrersWords D hF))
  · exact principalBasis_mul_left t (principalBasis_mul_right r (hasMonomialBasis_ferrersWords E hG))
  · exact principalBasis_mul_right (r * s) (hasMonomialBasis_ferrersWords K hH)

/-- The characteristic coefficient morphism of an affine family is over the coefficient base. -/
theorem familyToFerrers_comp_ferrersCycleMap_over_base {n : ℕ} (hn : 0 < n)
    (F : AffineFamily PlaneVar R n) :
    (familyToFerrers (S := S) hn F ≫ ferrersCycleMap S hn) ≫ cycleCoefficientToBase S n =
      Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
  rw [Category.assoc, ferrersCycleMap_comp_toBase, familyToFerrers_over_base]

/-- The cycle of a disjoint union of affine families is the product of their cycles. -/
theorem familyToFerrers_disjointUnion_comp_ferrersCycleMap {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (hC : IsCoprime F.ideal G.ideal)
    (hBase : (familyToFerrers (S := S) hn F ≫ ferrersCycleMap S hn) ≫ cycleCoefficientToBase S n =
      (familyToFerrers (S := S) hm G ≫ ferrersCycleMap S hm) ≫ cycleCoefficientToBase S m) :
    familyToFerrers (S := S) (Nat.add_pos_left hn m) (F.disjointUnion G hC) ≫
        ferrersCycleMap S (Nat.add_pos_left hn m) =
      pullback.lift (familyToFerrers (S := S) hn F ≫ ferrersCycleMap S hn)
        (familyToFerrers (S := S) hm G ≫ ferrersCycleMap S hm) hBase ≫ cycleMultiply S n m := by
  let H := F.disjointUnion G hC
  let hnm := Nat.add_pos_left hn m
  let left := familyToFerrers (S := S) hn F ≫ ferrersCycleMap S hn
  let right := familyToFerrers (S := S) hm G ≫ ferrersCycleMap S hm
  let output := familyToFerrers (S := S) hnm H ≫ ferrersCycleMap S hnm
  let pair := pullback.lift left right hBase
  change output = pair ≫ cycleMultiply S n m
  choose r D E K hr hF hG hH using exists_common_principal_bases_three F G H
  let cover : (Spec (CommRingCat.of R)).OpenCover := {
    I₀ := PrimeSpectrum R
    X p := Spec (CommRingCat.of (Localization.Away (r p)))
    f p := principalMap (r p)
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_, fun _ ↦ inferInstance⟩
      intro p
      use p
      have hp : p ∈ (principalMap (r p)).opensRange := by
        rw [principalMap_opensRange]
        exact (PrimeSpectrum.mem_basicOpen _ _).mpr (hr p)
      exact hp }
  apply cover.hom_ext
  intro p
  change PrimeSpectrum R at p
  let P := principalMap (r p)
  let f := basisChartPoint (S := S) (principalFamily F (r p)) (D p) (hF p)
  let g := basisChartPoint (S := S) (principalFamily G (r p)) (E p) (hG p)
  let k := basisChartPoint (S := S) (principalFamily H (r p)) (K p) (hH p)
  let leftLoc := Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn (D p) ≫
    ferrersCycleMap S hn
  let rightLoc := Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ferrersChartInclusion S hm (E p) ≫
    ferrersCycleMap S hm
  let outLoc := Spec.map (CommRingCat.ofHom k.toRingHom) ≫ ferrersChartInclusion S hnm (K p) ≫
    ferrersCycleMap S hnm
  have hl : P ≫ left = leftLoc := by
    simpa only [Category.assoc] using congrArg (· ≫ ferrersCycleMap S hn)
      (familyToFerrers_restrict hn F (r p) (D p) (hF p))
  have hg : P ≫ right = rightLoc := by
    simpa only [Category.assoc] using congrArg (· ≫ ferrersCycleMap S hm)
      (familyToFerrers_restrict hm G (r p) (E p) (hG p))
  have hk : P ≫ output = outLoc := by
    simpa only [Category.assoc] using congrArg (· ≫ ferrersCycleMap S hnm)
      (familyToFerrers_restrict hnm H (r p) (K p) (hH p))
  have hLocBase : leftLoc ≫ cycleCoefficientToBase S n = rightLoc ≫ cycleCoefficientToBase S m := by
    rw [← hl, ← hg]
    simpa only [left, right, Category.assoc] using congrArg (fun q ↦ P ≫ q) hBase
  have hPair : P ≫ pair = pullback.lift leftLoc rightLoc hLocBase := by
    apply pullback.hom_ext
    · simpa only [pair, Category.assoc, pullback.lift_fst] using hl
    · simpa only [pair, Category.assoc, pullback.lift_snd] using hg
  have hC' : IsCoprime (homEquivChartIdeal f).val (homEquivChartIdeal g).val := by
    dsimp only [f, g]
    rw [basisChartPoint_ideal, basisChartPoint_ideal]
    exact AffineFamily.baseChange_coprime _ hC
  have hK' : (homEquivChartIdeal k).val =
      (homEquivChartIdeal f).val ⊓ (homEquivChartIdeal g).val := by
    dsimp only [f, g, k, H]
    rw [basisChartPoint_ideal, basisChartPoint_ideal, basisChartPoint_ideal]
    change (AffineFamily.baseChange _ (F.disjointUnion G hC)).ideal = _
    rw [AffineFamily.baseChange_disjointUnion]
    rfl
  change P ≫ output = P ≫ pair ≫ cycleMultiply S n m
  rw [hk, ← Category.assoc, hPair]
  exact unionChartPoint_comp_ferrersCycleMap hn hm (D p) (E p) (K p) f g k hC' hK' hLocBase

end QtSelection.Geometry.MonomialChart.Atlas
