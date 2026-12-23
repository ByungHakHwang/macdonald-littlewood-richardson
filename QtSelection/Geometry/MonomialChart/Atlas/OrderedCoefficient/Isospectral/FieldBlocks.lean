import QtSelection.Geometry.CycleForm.PlaneBlocks
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Lift
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedBlocks

/-!
# Splitting a geometric point of the isospectral scheme

An ordered geometric point with cross-disjoint blocks gives the unique two
disjoint embedded families with the corresponding labels. Repeated labels
within one block retain their multiplicities.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart MvPolynomial Representable CycleForm

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S]
variable {K : Type u} [Field K] [Algebra S K] {n m : ℕ}

/-- A lift to the actual reduced isospectral fibre product with the specified labels. -/
def HasIsospectralLift (hn : 0 < n) (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn)
    (p : OrderedLabel.{u} n → K × K) : Prop :=
  ∃ q : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S hn,
    q ≫ isospectralToHilbert S hn = f ∧ q ≫ isospectralToOrderedPoints S hn = orderedPointOf S p

theorem hasIsospectralLift_iff_hasOrderedCoefficientLift (hn : 0 < n)
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn) (p : OrderedLabel.{u} n → K × K) :
    HasIsospectralLift S hn f p ↔ HasOrderedCoefficientLift S hn f p :=
  isospectralFieldLift_iff S hn f p

omit [Algebra ℚ S] in
theorem planeFamilyForm_chartAffineFamily {w : OrderedLabel.{u} n → ℕ × ℕ}
    (f : CoordinateRing S w →ₐ[S] K) :
    planeFamilyForm (chartAffineFamily f (by simp : Fintype.card (OrderedLabel.{u} n) = n)) =
      (pointOfHom f).cycleForm := by
  let P := pointOfHom f
  let : Module.Finite K (Plane (R := K) ⧸ P.toOperators.ideal) :=
    Module.Finite.of_basis P.toOperators.quotientBasis
  change planeQuotientForm P.toOperators.ideal = P.cycleForm
  rw [planeQuotientForm_eq_of_basis _ P.toOperators.quotientBasis]
  exact P.cycleForm_eq_quotient.symm

omit [Algebra ℚ S] in
theorem planeFamilyForm_chartAffineFamily_baseChange {R : Type u} [CommRing R] [Algebra S R]
    {w : OrderedLabel.{u} n → ℕ × ℕ} (f : CoordinateRing S w →ₐ[S] R) (g : R →ₐ[S] K)
    {i : OrderedLabel.{u} n} (hi : w i = (0, 0)) :
    planeFamilyForm ((chartAffineFamily f (by simp : Fintype.card (OrderedLabel.{u} n) = n)).baseChange
        g.toRingHom) = (pointOfHom f).cycleForm.map (MvPolynomial.map g.toRingHom) := by
  rw [← chartAffineFamily_comp g f _ hi, planeFamilyForm_chartAffineFamily, pointOfHom_comp,
    MatrixPoint.cycleForm_map]

omit [Algebra ℚ S] in
private theorem basisChartPoint_cycleForm (F : AffineFamily PlaneVar K n) (D : FerrersIndex.{u} n)
    (hB : HasMonomialBasis (ferrersWords D) F.ideal) :
    (pointOfHom (basisChartPoint (S := S) F D hB)).cycleForm = planeFamilyForm F := by
  let P := pointOfHom (basisChartPoint (S := S) F D hB)
  have hI : P.toOperators.ideal = F.ideal := basisChartPoint_ideal (S := S) F D hB
  let e := Ideal.quotientEquivAlgOfEq K hI
  let B := P.toOperators.quotientBasis
  have hEquiv := formOfAlgebra_mapEquiv e B
    (Ideal.Quotient.mk P.toOperators.ideal (X .x)) (Ideal.Quotient.mk P.toOperators.ideal (X .y))
  change P.cycleForm = planeQuotientForm F.ideal
  rw [P.cycleForm_eq_quotient, planeQuotientForm_eq_of_basis F.ideal (B.map e.toLinearEquiv)]
  exact hEquiv.symm

/-- The labels lift an affine field family precisely when their characteristic form agrees. -/
theorem hasIsospectralLift_family_iff (hn : 0 < n) (F : AffineFamily PlaneVar K n)
    (p : OrderedLabel.{u} n → K × K) :
    HasIsospectralLift S hn (familyToFerrers (S := S) hn F) p ↔
      planeFamilyForm F = orderedPointForm p := by
  obtain ⟨D₀, hD, hBasis⟩ := F.exists_field_ferrers_basis
  let D : FerrersIndex.{u} n := ⟨⟨D₀, hD⟩⟩
  let hB := hasMonomialBasis_ferrersWords D hBasis
  rw [hasIsospectralLift_iff_hasOrderedCoefficientLift, hasOrderedCoefficientLift_iff,
    familyToFerrers_of_basis hn F D hB, chartOrderedPoint_compatible_iff, basisChartPoint_cycleForm]

/-- The two labelled blocks of an actual geometric isospectral point determine a unique disjoint
pair of families, each with an actual isospectral lift. -/
theorem existsUnique_isospectralBlockFamilies [IsAlgClosed K]
    (hn : 0 < n) (hm : 0 < m) (F : AffineFamily PlaneVar K (n + m))
    (p : OrderedLabel.{u} n → K × K) (q : OrderedLabel.{u} m → K × K)
    (hsep : ∀ i j, p i ≠ q j)
    (hLift : HasIsospectralLift S (Nat.add_pos_left hn m)
      (familyToFerrers (S := S) (Nat.add_pos_left hn m) F) (orderedAppend p q)) :
    ∃! G : AffineFamily PlaneVar K n × AffineFamily PlaneVar K m,
      IsCoprime G.1.ideal G.2.ideal ∧ G.1.ideal ⊓ G.2.ideal = F.ideal ∧
      HasIsospectralLift S hn (familyToFerrers (S := S) hn G.1) p ∧
      HasIsospectralLift S hm (familyToFerrers (S := S) hm G.2) q := by
  have hForm := (hasIsospectralLift_family_iff S (Nat.add_pos_left hn m) F (orderedAppend p q)).mp hLift
  rw [orderedPointForm, orderedCycle_orderedAppend] at hForm
  have hDisjoint : Disjoint (orderedCycle p) (orderedCycle q) := by
    apply Multiset.disjoint_left.mpr
    intro a hp hq
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hp
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hq
    exact hsep i j (hi.trans hj.symm)
  simpa only [hasIsospectralLift_family_iff, orderedPointForm] using
    existsUnique_planeFamily_blocks F (card_orderedCycle p) (card_orderedCycle q) hDisjoint hForm

end QtSelection.Geometry.MonomialChart.Atlas
