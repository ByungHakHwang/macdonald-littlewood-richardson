import QtSelection.Geometry.AffineFamily.Complementary
import QtSelection.Geometry.GeometricPoints
import QtSelection.Geometry.MonomialChart.Atlas.ChartPoint
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks

/-!
# Scheme-theoretic splitting on a framed pencil open

When all cross-block projected coordinate differences are units, the pencil
equations give complementary affine families. Their geometric fibres determine
the two lengths, and on a reduced base they determine characteristic-form
compatibility with the ordered blocks.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable CycleForm

universe u

variable {R T : Type u} [CommRing R] [CommRing T] {n m : ℕ}

/-- Apply a homomorphism of coefficient rings to all labelled coordinates. -/
private def mapOrdered (g : R →+* T) {r : ℕ} (p : OrderedLabel.{u} r → R × R) :
    OrderedLabel.{u} r → T × T := fun i ↦ (g (p i).1, g (p i).2)

private theorem mapOrdered_append (g : R →+* T) (p : OrderedLabel.{u} n → R × R)
    (q : OrderedLabel.{u} m → R × R) :
    mapOrdered g (orderedAppend p q) = orderedAppend (mapOrdered g p) (mapOrdered g q) := by
  funext k
  rcases k with ⟨i⟩
  refine Fin.addCases ?_ ?_ i
  · intro j; simp [mapOrdered, orderedAppend]
  · intro j; simp [mapOrdered, orderedAppend]

private theorem orderedCycle_mapOrdered (g : R →+* T) {r : ℕ} (p : OrderedLabel.{u} r → R × R) :
    (orderedCycle p).map (fun a ↦ (g a.1, g a.2)) = orderedCycle (mapOrdered g p) := by
  rw [orderedCycle, orderedCycle, Multiset.map_map]
  rfl

variable (S : Type u) [CommRing S] [Algebra S R] [Algebra S T]

private theorem orderedPointOf_mapOrdered (g : R →ₐ[S] T) {r : ℕ}
    (p : OrderedLabel.{u} r → R × R) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ orderedPointOf S p =
      orderedPointOf S (mapOrdered g.toRingHom p) :=
  orderedPointOf_natural S g p

private abbrev chartBlockFamily {D : FerrersIndex.{u} (n + m)}
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R) : AffineFamily PlaneVar R (n + m) :=
  chartAffineFamily f (by simp)

private theorem fieldBlockFamilies_of_chartPencil {K : Type u} [Field K] [IsAlgClosed K] [Algebra S K]
    (hn : 0 < n) (D : FerrersIndex.{u} (n + m))
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R) (g : R →ₐ[S] K)
    (p : OrderedLabel.{u} n → R × R) (q : OrderedLabel.{u} m → R × R) (s : R)
    (hsep : ∀ i j, IsUnit (pencilValue s (p i) - pencilValue s (q j)))
    (hForm : (pointOfHom f).cycleForm = orderedPointForm (orderedAppend p q)) :
    ∃ G : AffineFamily PlaneVar K n × AffineFamily PlaneVar K m,
      G.1.ideal = (affinePlaneBlockIdeal (chartBlockFamily S f).ideal (orderedCycle p) s).map
        (MvPolynomial.map g.toRingHom) ∧
      G.2.ideal = (affinePlaneBlockIdeal (chartBlockFamily S f).ideal (orderedCycle q) s).map
        (MvPolynomial.map g.toRingHom) ∧
      planeFamilyForm G.1 = orderedPointForm (mapOrdered g.toRingHom p) ∧
      planeFamilyForm G.2 = orderedPointForm (mapOrdered g.toRingHom q) := by
  let F := (chartBlockFamily S f).baseChange g.toRingHom
  let p' := mapOrdered g.toRingHom p
  let q' := mapOrdered g.toRingHom q
  obtain ⟨i, hi⟩ := ferrersWords_hasOne (Nat.add_pos_left hn m) D
  have hForm' : planeFamilyForm F = cyclePolynomial (orderedCycle p' + orderedCycle q') := by
    change planeFamilyForm ((chartBlockFamily S f).baseChange g.toRingHom) = _
    rw [planeFamilyForm_chartAffineFamily_baseChange S f g hi, hForm, orderedPointForm_map]
    change orderedPointForm (mapOrdered g.toRingHom (orderedAppend p q)) = _
    rw [mapOrdered_append, orderedPointForm, orderedCycle_orderedAppend]
  have hsep' : ∀ x ∈ orderedCycle p', ∀ y ∈ orderedCycle q',
      pencilValue (g s) x ≠ pencilValue (g s) y := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hy
    have hUnit := (hsep a b).map g.toRingHom
    apply hUnit.ne_zero
    simpa only [pencilValue, mapOrdered, p', q', map_sub, map_add, map_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using sub_eq_zero.mpr hxy
  obtain ⟨G, hG₁, hG₂, hF₁, hF₂⟩ := exists_planeFamily_blocks_of_pencil F
    (by simp [orderedCycle] : (orderedCycle p').card = n)
    (by simp [orderedCycle] : (orderedCycle q').card = m) (g s) hsep' hForm'
  refine ⟨G, ?_, ?_, hF₁, hF₂⟩
  · rw [hG₁, affinePlaneBlockIdeal_baseChange, orderedCycle_mapOrdered]
    rfl
  · rw [hG₂, affinePlaneBlockIdeal_baseChange, orderedCycle_mapOrdered]
    rfl

private theorem fieldFamily_finrank {K : Type*} [Field K] {r : ℕ} (F : AffineFamily PlaneVar K r) :
    Module.finrank K (Plane (R := K) ⧸ F.ideal) = r := by
  have h := F.rankAtStalk_eq ⟨⊥, Ideal.isPrime_bot⟩
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  exact h

local instance geometricFieldBase (x : PrimeSpectrum R) : Algebra S (AlgebraicClosure x.asIdeal.ResidueField) :=
  ((geometricResidueMap x).comp (algebraMap S R)).toAlgebra

private def geometricFieldHom (x : PrimeSpectrum R) : R →ₐ[S] AlgebraicClosure x.asIdeal.ResidueField where
  __ := geometricResidueMap x
  commutes' _ := rfl

section Reduced

variable [Algebra ℚ S] [IsReduced R]

private theorem cycleCompatibility_of_geometricFamilyForms {r : ℕ} (hr : 0 < r)
    (F : AffineFamily PlaneVar R r) (p : OrderedLabel.{u} r → R × R)
    (h : ∀ x : PrimeSpectrum R, planeFamilyForm (F.baseChange (geometricResidueMap x)) =
      orderedPointForm (mapOrdered (geometricResidueMap x) p)) :
    familyToFerrers (S := S) hr F ≫ ferrersCycleMap S hr = orderedPointOf S p ≫ orderedCycleMap S r := by
  apply specHom_ext_of_geometricResidueMap
  intro x
  let g := geometricFieldHom S x
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (familyToFerrers hr F ≫ ferrersCycleMap S hr) =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (orderedPointOf S p ≫ orderedCycleMap S r)
  rw [← Category.assoc, ← Category.assoc, ← familyToFerrers_natural hr F g, orderedPointOf_mapOrdered]
  apply (hasOrderedCoefficientLift_iff S hr _ _).mp
  apply (hasIsospectralLift_iff_hasOrderedCoefficientLift S hr _ _).mp
  apply (hasIsospectralLift_family_iff S hr _ _).mpr
  exact h x

/-- Over a reduced affine base, a framed output with a unit-separating pencil splits into
two compatible isospectral maps with the prescribed labels. -/
theorem exists_chartIsospectralBlocks_of_pencil (hn : 0 < n) (hm : 0 < m)
    (D : FerrersIndex.{u} (n + m)) (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (p : OrderedLabel.{u} n → R × R) (q : OrderedLabel.{u} m → R × R) (s : R)
    (hsep : ∀ i j, IsUnit (pencilValue s (p i) - pencilValue s (q j)))
    (hForm : (pointOfHom f).cycleForm = orderedPointForm (orderedAppend p q)) :
    ∃ (G : AffineFamily PlaneVar R n) (H : AffineFamily PlaneVar R m),
      G.ideal = affinePlaneBlockIdeal (chartBlockFamily S f).ideal (orderedCycle p) s ∧
      H.ideal = affinePlaneBlockIdeal (chartBlockFamily S f).ideal (orderedCycle q) s ∧
      IsCoprime G.ideal H.ideal ∧ G.ideal ⊓ H.ideal = (chartBlockFamily S f).ideal ∧
      (∃ x : Spec (CommRingCat.of R) ⟶ isospectralHilbertScheme S hn,
        x ≫ isospectralToHilbert S hn = familyToFerrers (S := S) hn G ∧
        x ≫ isospectralToOrderedPoints S hn = orderedPointOf S p) ∧
      (∃ y : Spec (CommRingCat.of R) ⟶ isospectralHilbertScheme S hm,
        y ≫ isospectralToHilbert S hm = familyToFerrers (S := S) hm H ∧
        y ≫ isospectralToOrderedPoints S hm = orderedPointOf S q) := by
  let F := chartBlockFamily S f
  let I := affinePlaneBlockIdeal F.ideal (orderedCycle p) s
  let J := affinePlaneBlockIdeal F.ideal (orderedCycle q) s
  have hsep' : ∀ a ∈ orderedCycle p, ∀ b ∈ orderedCycle q,
      IsUnit (pencilValue s a - pencilValue s b) := by
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
    exact hsep i j
  have hForm' : formOfAlgebra (pointOfHom f).toOperators.quotientBasis
      (Ideal.Quotient.mk F.ideal (MvPolynomial.X .x))
      (Ideal.Quotient.mk F.ideal (MvPolynomial.X .y)) = cyclePolynomial (orderedCycle p + orderedCycle q) := by
    exact (pointOfHom f).cycleForm_eq_quotient.symm.trans
      (hForm.trans (by rw [orderedPointForm, orderedCycle_orderedAppend]))
  obtain ⟨hC, hI⟩ := affinePlaneBlockIdeal_isCoprime_inf F.ideal
    (pointOfHom f).toOperators.quotientBasis hsep' hForm'
  change IsCoprime I J at hC
  change I ⊓ J = F.ideal at hI
  obtain ⟨hFinI, hProjI⟩ := AffineFamily.quotient_finite_projective_of_complementary_left F I J hC hI.symm
  obtain ⟨hFinJ, hProjJ⟩ := AffineFamily.quotient_finite_projective_of_complementary_left F J I hC.symm
    (hI.symm.trans (inf_comm I J))
  let : Module.Finite R (Plane (R := R) ⧸ I) := hFinI
  let : Module.Projective R (Plane (R := R) ⧸ I) := hProjI
  let : Module.Finite R (Plane (R := R) ⧸ J) := hFinJ
  let : Module.Projective R (Plane (R := R) ⧸ J) := hProjJ
  have hRankI (x : PrimeSpectrum R) : Module.finrank x.asIdeal.ResidueField
      (Plane (R := x.asIdeal.ResidueField) ⧸ I.map (MvPolynomial.map (algebraMap R x.asIdeal.ResidueField))) = n := by
    obtain ⟨B, hB, _⟩ := fieldBlockFamilies_of_chartPencil S hn D f (geometricFieldHom S x) p q s hsep hForm
    rw [← AffineFamily.rankAtStalk_quotient_eq_finrank_residueField,
      AffineFamily.rankAtStalk_quotient_eq_finrank_of_residueField_extension I x
        (algebraMap x.asIdeal.ResidueField (AlgebraicClosure x.asIdeal.ResidueField))]
    change Module.finrank _ (Plane (R := AlgebraicClosure x.asIdeal.ResidueField) ⧸
      I.map (MvPolynomial.map (geometricFieldHom S x).toRingHom)) = n
    have hB' : I.map (MvPolynomial.map (geometricFieldHom S x).toRingHom) = B.1.ideal := hB.symm
    exact (Ideal.quotientEquivAlgOfEq _ hB').toLinearEquiv.finrank_eq.trans (fieldFamily_finrank B.1)
  have hRankJ (x : PrimeSpectrum R) : Module.finrank x.asIdeal.ResidueField
      (Plane (R := x.asIdeal.ResidueField) ⧸ J.map (MvPolynomial.map (algebraMap R x.asIdeal.ResidueField))) = m := by
    obtain ⟨B, _, hB, _⟩ := fieldBlockFamilies_of_chartPencil S hn D f (geometricFieldHom S x) p q s hsep hForm
    rw [← AffineFamily.rankAtStalk_quotient_eq_finrank_residueField,
      AffineFamily.rankAtStalk_quotient_eq_finrank_of_residueField_extension J x
        (algebraMap x.asIdeal.ResidueField (AlgebraicClosure x.asIdeal.ResidueField))]
    change Module.finrank _ (Plane (R := AlgebraicClosure x.asIdeal.ResidueField) ⧸
      J.map (MvPolynomial.map (geometricFieldHom S x).toRingHom)) = m
    have hB' : J.map (MvPolynomial.map (geometricFieldHom S x).toRingHom) = B.2.ideal := hB.symm
    exact (Ideal.quotientEquivAlgOfEq _ hB').toLinearEquiv.finrank_eq.trans (fieldFamily_finrank B.2)
  let G := AffineFamily.complementaryLeft F I J hC hI.symm hRankI
  let H := AffineFamily.complementaryRight F I J hC hI.symm hRankJ
  have hc₁ := cycleCompatibility_of_geometricFamilyForms S hn G p (fun a ↦ by
    obtain ⟨B, hB, _, hF, _⟩ := fieldBlockFamilies_of_chartPencil S hn D f (geometricFieldHom S a) p q s hsep hForm
    have hEq : G.baseChange (geometricResidueMap a) = B.1 := AffineFamily.ext hB.symm
    rw [hEq]
    exact hF)
  have hc₂ := cycleCompatibility_of_geometricFamilyForms S hm H q (fun a ↦ by
    obtain ⟨B, _, hB, _, hF⟩ := fieldBlockFamilies_of_chartPencil S hn D f (geometricFieldHom S a) p q s hsep hForm
    have hEq : H.baseChange (geometricResidueMap a) = B.2 := AffineFamily.ext hB.symm
    rw [hEq]
    exact hF)
  refine ⟨G, H, rfl, rfl, hC, hI, ?_, ?_⟩
  · exact ⟨isospectralLift S hn _ _ hc₁, isospectralLift_toHilbert S hn _ _ hc₁,
      isospectralLift_toOrderedPoints S hn _ _ hc₁⟩
  · exact ⟨isospectralLift S hm _ _ hc₂, isospectralLift_toHilbert S hm _ _ hc₂,
      isospectralLift_toOrderedPoints S hm _ _ hc₂⟩

end Reduced

end QtSelection.Geometry.MonomialChart.Atlas
