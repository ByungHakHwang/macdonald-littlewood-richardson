import QtSelection.Geometry.CycleForm.SupportConverse
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral

/-!
# Disjointness of geometric points of the isospectral schemes

For field-valued points over an algebraically closed field, the finite
families are disjoint exactly when the two blocks of ordered labels are
separated. A repeated label inside one block is allowed.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

universe u

variable {n m : ℕ} {K : Type u}

theorem orderedCycle_disjoint_iff_crossSeparated
    (p : OrderedLabel.{u} n → K × K) (q : OrderedLabel.{u} m → K × K) :
    Disjoint (orderedCycle p) (orderedCycle q) ↔ ∀ i j, p i ≠ q j := by
  rw [Multiset.disjoint_left]
  constructor
  · intro h i j he
    have hp : p i ∈ orderedCycle p := Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    have hq : q j ∈ orderedCycle q := Multiset.mem_map.mpr ⟨j, by simp, rfl⟩
    exact h hp (he.symm ▸ hq)
  · intro h s hp hq
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hp
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hq
    exact h i j (hi.trans hj.symm)

variable {S : Type u} [CommRing S] [Field K] [IsAlgClosed K] [Algebra S K]

/-- Ordered lifts of two finite families detect comaximality by comparing
the labels across the blocks. -/
theorem isCoprime_iff_crossSeparated_of_orderedCoefficientLifts
    (hn : 0 < n) (hm : 0 < m) (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m)
    (p : OrderedLabel.{u} n → K × K) (q : OrderedLabel.{u} m → K × K)
    (hp : HasOrderedCoefficientLift S hn (familyToFerrers (S := S) hn F) p)
    (hq : HasOrderedCoefficientLift S hm (familyToFerrers (S := S) hm G) q) :
    IsCoprime F.ideal G.ideal ↔ ∀ i j, p i ≠ q j := by
  obtain ⟨U, hU, hF⟩ := F.exists_field_ferrers_basis
  obtain ⟨V, hV, hG⟩ := G.exists_field_ferrers_basis
  let D : FerrersIndex.{u} n := ⟨⟨U, hU⟩⟩
  let E : FerrersIndex.{u} m := ⟨⟨V, hV⟩⟩
  let bF := hasMonomialBasis_ferrersWords D hF
  let bG := hasMonomialBasis_ferrersWords E hG
  let f := basisChartPoint (S := S) F D bF
  let g := basisChartPoint (S := S) G E bG
  rw [familyToFerrers_of_basis hn F D bF] at hp
  rw [familyToFerrers_of_basis hm G E bG] at hq
  have hc₁ := (chartOrderedPoint_compatible_iff S hn D f p).mp
    ((hasOrderedCoefficientLift_iff S hn _ p).mp hp)
  have hc₂ := (chartOrderedPoint_compatible_iff S hm E g q).mp
    ((hasOrderedCoefficientLift_iff S hm _ q).mp hq)
  rw [(pointOfHom f).cycleForm_eq_quotient, orderedPointForm] at hc₁
  rw [(pointOfHom g).cycleForm_eq_quotient, orderedPointForm] at hc₂
  have hComax := MonomialChart.isCoprime_iff_disjoint_cycles _ _
    (pointOfHom f).toOperators.quotientBasis (pointOfHom g).toOperators.quotientBasis hc₁ hc₂
  change IsCoprime (homEquivChartIdeal f).val (homEquivChartIdeal g).val ↔
    Disjoint (orderedCycle p) (orderedCycle q) at hComax
  rw [basisChartPoint_ideal, basisChartPoint_ideal] at hComax
  exact hComax.trans (orderedCycle_disjoint_iff_crossSeparated p q)

variable [Algebra ℚ S]

omit [IsAlgClosed K] in
/-- An actual isospectral point above a finite family is an ordered lift of
its characteristic coefficient point. -/
theorem hasOrderedCoefficientLift_of_isospectralPoint (hn : 0 < n)
    (x : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S hn)
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn) (p : OrderedLabel.{u} n → K × K)
    (hF : x ≫ isospectralToHilbert S hn = f)
    (hp : x ≫ isospectralToOrderedPoints S hn = orderedPointOf S p) :
    HasOrderedCoefficientLift S hn f p := by
  apply (reducedOrderedLift_iff S hn f p).mp
  let e := isospectralHilbertSchemeIso S hn
  refine ⟨x ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← isospectralHilbertSchemeIso_hom_toHilbert,
      Iso.inv_hom_id_assoc]
    exact hF
  · rw [Category.assoc, ← isospectralHilbertSchemeIso_hom_toPoints,
      Iso.inv_hom_id_assoc]
    exact hp

/-- For two geometric points of the actual isospectral schemes, the
underlying families are comaximal iff all cross-block labels differ. -/
theorem isCoprime_iff_crossSeparated_of_isospectralPoints
    (hn : 0 < n) (hm : 0 < m) (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m)
    (p : OrderedLabel.{u} n → K × K) (q : OrderedLabel.{u} m → K × K)
    (x : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S hn)
    (y : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S hm)
    (hF : x ≫ isospectralToHilbert S hn = familyToFerrers (S := S) hn F)
    (hG : y ≫ isospectralToHilbert S hm = familyToFerrers (S := S) hm G)
    (hp : x ≫ isospectralToOrderedPoints S hn = orderedPointOf S p)
    (hq : y ≫ isospectralToOrderedPoints S hm = orderedPointOf S q) :
    IsCoprime F.ideal G.ideal ↔ ∀ i j, p i ≠ q j :=
  isCoprime_iff_crossSeparated_of_orderedCoefficientLifts hn hm F G p q
    (hasOrderedCoefficientLift_of_isospectralPoint hn x _ p hF hp)
    (hasOrderedCoefficientLift_of_isospectralPoint hm y _ q hG hq)

end QtSelection.Geometry.MonomialChart.Atlas
