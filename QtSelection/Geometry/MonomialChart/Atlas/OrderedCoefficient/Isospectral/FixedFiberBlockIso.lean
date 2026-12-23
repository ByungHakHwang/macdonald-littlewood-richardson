import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiberBlockRecovery
import Mathlib.AlgebraicGeometry.Artinian

/-!
# Block factorization of a fixed Hilbert fibre

The open of a fixed disjoint union's actual isospectral fibre corresponding
to the standard ordered allocation is the product of the two actual fibres.
Here the product is over the field of the Hilbert point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart

universe u

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n m : ℕ}

/-- The actual scheme fibre over an embedded finite family over the base field. -/
abbrev isospectralFamilyFiber {r : ℕ} (hr : 0 < r) (F : AffineFamily PlaneVar K r) : Scheme.{u} :=
  pullback (familyToFerrers (S := K) hr F) (isospectralToHilbert K hr)

/-- The structure map of the actual fibre to the field of the family. -/
abbrev isospectralFamilyFiberToField {r : ℕ} (hr : 0 < r) (F : AffineFamily PlaneVar K r) :
    isospectralFamilyFiber K hr F ⟶ Spec (CommRingCat.of K) :=
  pullback.fst (familyToFerrers (S := K) hr F) (isospectralToHilbert K hr)

/-- The actual fibre maps to the space of ordered coordinates. -/
abbrev isospectralFamilyFiberToOrderedPoints {r : ℕ} (hr : 0 < r) (F : AffineFamily PlaneVar K r) :
    isospectralFamilyFiber K hr F ⟶ orderedPointSpace K r :=
  pullback.snd (familyToFerrers (S := K) hr F) (isospectralToHilbert K hr) ≫ isospectralToOrderedPoints K hr

private instance familyFiber_isAffine {r : ℕ} (hr : 0 < r) (F : AffineFamily PlaneVar K r) :
    IsAffine (isospectralFamilyFiber K hr F) :=
  isAffine_of_isAffineHom (isospectralFamilyFiberToField K hr F)

omit [IsAlgClosed K] in
private theorem familyFiber_finite_discrete {r : ℕ} (hr : 0 < r) (F : AffineFamily PlaneVar K r) :
    Finite (isospectralFamilyFiber K hr F) ∧ DiscreteTopology (isospectralFamilyFiber K hr F) := by
  let T := isospectralFamilyFiber K hr F
  let e := T.isoSpec
  let z := e.inv ≫ isospectralFamilyFiberToField K hr F
  let R := Γ(T, ⊤)
  let f := Spec.preimage z
  let : Algebra K R := f.hom.toAlgebra
  have hz : IsFinite z := inferInstanceAs (IsFinite (e.inv ≫ isospectralFamilyFiberToField K hr F))
  have hz' : IsFinite (Spec.map f) := (Spec.map_preimage z).symm ▸ hz
  have : Module.Finite K R := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff f).mp hz')
  let : IsArtinianRing R := IsArtinianRing.of_finite K R
  exact ⟨Finite.of_equiv _ e.hom.homeomorph.symm.toEquiv, e.hom.homeomorph.symm.discreteTopology⟩

omit [IsAlgClosed K] [Algebra ℚ K] in
private theorem specAlgebraMap_self : Spec.algebraMap K K = 𝟙 (Spec (CommRingCat.of K)) := by simp

variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)

/-- The prescribed-allocation open of the actual fibre of a fixed disjoint union. -/
def isospectralUnionFiberSelectorOpen (a b : Plane (R := K)) :
    (isospectralFamilyFiber K h (F.disjointUnion G hC)).Opens :=
  isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) ⁻¹ᵁ orderedBlockSelectorOpen K n m a b

local notation "Y" => pullback (isospectralFamilyFiberToField K hn F) (isospectralFamilyFiberToField K hm G)
local notation "U" => isospectralPairDisjointOpen K hn hm
local notation "W" => isospectralBlocksSeparatedOpen K h
local notation "π₁" => pullback.fst (isospectralToBase K hn) (isospectralToBase K hm)
local notation "π₂" => pullback.snd (isospectralToBase K hn) (isospectralToBase K hm)
local notation "x₁" => familyToFerrers (S := K) hn F
local notation "x₂" => familyToFerrers (S := K) hm G
local notation "x" => familyToFerrers (S := K) h (F.disjointUnion G hC)
local notation "p₁" => isospectralToHilbert K hn
local notation "p₂" => isospectralToHilbert K hm
local notation "p" => isospectralToHilbert K h
local notation "y₁" => pullback.fst (isospectralFamilyFiberToField K hn F) (isospectralFamilyFiberToField K hm G)
local notation "y₂" => pullback.snd (isospectralFamilyFiberToField K hn F) (isospectralFamilyFiberToField K hm G)
local notation "kY" => y₁ ≫ pullback.fst x₁ p₁
local notation "Z₀" => isospectralFamilyFiber K h (F.disjointUnion G hC)

omit [IsAlgClosed K] in
private theorem familyFiber_snd_toBase {r : ℕ} (hr : 0 < r) (A : AffineFamily PlaneVar K r) :
    pullback.snd (familyToFerrers (S := K) hr A) (isospectralToHilbert K hr) ≫ isospectralToBase K hr =
      isospectralFamilyFiberToField K hr A := by
  change _ ≫ (_ ≫ ferrersToBase K hr) = _
  rw [← Category.assoc, ← pullback.condition, Category.assoc, familyToFerrers_over_base]
  change _ ≫ Spec.algebraMap K K = _
  rw [specAlgebraMap_self, Category.comp_id]

private def productFiberToPair : Y ⟶ isospectralPair K hn hm :=
  pullback.lift (y₁ ≫ pullback.snd x₁ p₁) (y₂ ≫ pullback.snd x₂ p₂) (by
    rw [Category.assoc, Category.assoc, familyFiber_snd_toBase K hn F, familyFiber_snd_toBase K hm G]
    exact pullback.condition (f := isospectralFamilyFiberToField K hn F)
      (g := isospectralFamilyFiberToField K hm G))

omit [IsAlgClosed K] in
@[reassoc]
private theorem productFiberToPair_hilbert :
    productFiberToPair K hn hm F G ≫ isospectralPairToHilbert K hn hm =
      kY ≫ familyPairToFerrers (S := K) hn hm F G := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, isospectralPairToHilbert_fst, familyPairToFerrers_fst,
      productFiberToPair, pullback.lift_fst_assoc, Category.assoc,
      ← pullback.condition (f := x₁) (g := p₁), Category.assoc]
  · rw [Category.assoc, Category.assoc, isospectralPairToHilbert_snd, familyPairToFerrers_snd,
      productFiberToPair, pullback.lift_snd_assoc, Category.assoc,
      ← pullback.condition (f := x₂) (g := p₂), ← Category.assoc]
    exact congrArg (· ≫ x₂) (pullback.condition (f := isospectralFamilyFiberToField K hn F)
      (g := isospectralFamilyFiberToField K hm G)).symm

private def productFiberToDisjoint : Y ⟶ (U : Scheme) :=
  IsOpenImmersion.lift (U).ι (productFiberToPair K hn hm F G) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (productFiberToPair K hn hm F G ≫ isospectralPairToHilbert K hn hm) z ∈ disjointPairOpen K hn hm
    rw [productFiberToPair_hilbert, ← familyPairToDisjointOpen_comp hn hm F G hC]
    exact (familyPairToDisjointOpen hn hm F G hC (kY z)).property)

omit [IsAlgClosed K] in
@[reassoc (attr := simp)]
private theorem productFiberToDisjoint_ι : productFiberToDisjoint K hn hm F G hC ≫ (U).ι =
    productFiberToPair K hn hm F G := IsOpenImmersion.lift_fac _ _ _

omit [IsAlgClosed K] in
@[reassoc]
private theorem productFiberToDisjoint_toBase :
    productFiberToDisjoint K hn hm F G hC ≫ isospectralPairDisjointOpenToBase K hn hm = kY := by
  rw [isospectralPairDisjointOpenToBase, productFiberToDisjoint_ι_assoc, isospectralPairToBase,
    productFiberToPair, pullback.lift_fst_assoc, Category.assoc, familyFiber_snd_toBase K hn F]

omit [IsAlgClosed K] in
@[reassoc]
private theorem productFiberToDisjoint_toHilbertOpen :
    productFiberToDisjoint K hn hm F G hC ≫ isospectralPairDisjointToHilbertOpen K hn hm =
      kY ≫ familyPairToDisjointOpen (S := K) hn hm F G hC := by
  apply (cancel_mono (disjointPairOpen K hn hm).ι).mp
  simp only [Category.assoc, isospectralPairDisjointToHilbertOpen_comp_ι,
    productFiberToDisjoint_ι_assoc, productFiberToPair_hilbert, familyPairToDisjointOpen_comp]

private def productFiberToUnion : Y ⟶ Z₀ :=
  pullback.lift kY
    (productFiberToDisjoint K hn hm F G hC ≫ (isospectralDisjointBlockIso K hn hm h).hom ≫ (W).ι) (by
      simp only [Category.assoc, isospectralDisjointBlockIso_hom_toHilbert, isospectralPairUnionHilbertMap]
      rw [← Category.assoc (productFiberToDisjoint K hn hm F G hC), productFiberToDisjoint_toHilbertOpen,
        Category.assoc, familyPairToDisjointOpen_comp_globalUnionToFerrers, Category.assoc])

variable {a b : Plane (R := K)} (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)

local notation "Z" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "kZ" => Scheme.Opens.ι Z ≫ pullback.fst x p

/-- Concatenating the two ordered fibres lands in the prescribed allocation. -/
def productFiberToUnionSelector : Y ⟶ (Z : Scheme) :=
  IsOpenImmersion.lift (Z).ι (productFiberToUnion K hn hm h F G hC) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (productFiberToUnion K hn hm h F G hC ≫
      isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC)) z ∈ orderedBlockSelectorOpen K n m a b
    simp only [productFiberToUnion, pullback.lift_snd_assoc, Category.assoc,
      isospectralDisjointBlockIso_hom_toOrderedPoints]
    change (productFiberToDisjoint K hn hm F G hC ≫ isospectralPairUnionOrderedMap K hn hm) z ∈ _
    apply isospectralPair_mem_selector_of_fixed_hilbert K hn hm F G hC ha hb hab _ kY
      (productFiberToDisjoint_toBase K hn hm F G hC) ?_ ?_ z
    · simpa only [Category.assoc, isospectralPairToHilbert_fst, familyPairToFerrers_fst,
        productFiberToDisjoint_ι_assoc] using congrArg (· ≫ pullback.fst _ _)
          (productFiberToPair_hilbert K hn hm F G)
    · simpa only [Category.assoc, isospectralPairToHilbert_snd, familyPairToFerrers_snd,
        productFiberToDisjoint_ι_assoc] using congrArg (· ≫ pullback.snd _ _)
          (productFiberToPair_hilbert K hn hm F G))

@[reassoc (attr := simp)]
private theorem productFiberToUnionSelector_ι :
    productFiberToUnionSelector K hn hm h F G hC ha hb hab ≫ (Z).ι =
      productFiberToUnion K hn hm h F G hC := IsOpenImmersion.lift_fac _ _ _

private def unionSelectorToSeparated : (Z : Scheme) ⟶ (W : Scheme) :=
  IsOpenImmersion.lift (W).ι ((Z).ι ≫ pullback.snd x p) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    apply orderedBlockSelectorOpen_le_separated K n m a b
    exact z.property)

omit [IsAlgClosed K] in
@[reassoc (attr := simp)]
private theorem unionSelectorToSeparated_ι : unionSelectorToSeparated K h F G hC (a := a) (b := b) ≫ (W).ι =
    (Z).ι ≫ pullback.snd x p := IsOpenImmersion.lift_fac _ _ _

private def unionSelectorToDisjoint : (Z : Scheme) ⟶ (U : Scheme) :=
  unionSelectorToSeparated K h F G hC ≫ (isospectralDisjointBlockIso K hn hm h).inv

@[reassoc (attr := simp)]
private theorem unionSelectorToDisjoint_toSeparated :
    unionSelectorToDisjoint K hn hm h F G hC (a := a) (b := b) ≫
      (isospectralDisjointBlockIso K hn hm h).hom = unionSelectorToSeparated K h F G hC := by
  rw [unionSelectorToDisjoint, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem unionSelectorToDisjoint_toOrdered :
    unionSelectorToDisjoint K hn hm h F G hC (a := a) (b := b) ≫ isospectralPairUnionOrderedMap K hn hm =
      (Z).ι ≫ isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) := by
  rw [isospectralPairUnionOrderedMap, ← isospectralDisjointBlockIso_hom_toOrderedPoints K hn hm h]
  simp only [unionSelectorToDisjoint_toSeparated_assoc, unionSelectorToSeparated_ι_assoc]

private theorem unionSelectorToDisjoint_toHilbert :
    unionSelectorToDisjoint K hn hm h F G hC (a := a) (b := b) ≫ isospectralPairUnionHilbertMap K hn hm h = kZ ≫ x := by
  rw [← isospectralDisjointBlockIso_hom_toHilbert K hn hm h,
    unionSelectorToDisjoint_toSeparated_assoc, unionSelectorToSeparated_ι_assoc,
    ← pullback.condition (f := x) (g := p), Category.assoc]

private theorem unionSelectorToDisjoint_toBase :
    unionSelectorToDisjoint K hn hm h F G hC (a := a) (b := b) ≫ isospectralPairDisjointOpenToBase K hn hm = kZ := by
  rw [← isospectralPairUnionOrderedMap_comp_toBase, ← Category.assoc, unionSelectorToDisjoint_toOrdered]
  change ((Z).ι ≫ pullback.snd x p ≫ isospectralToOrderedPoints K h) ≫ orderedPointToBase K (n + m) = _
  rw [Category.assoc, Category.assoc, isospectralToOrderedPoints_comp_toBase, familyFiber_snd_toBase K h]

include ha hb in
private theorem unionSelectorToDisjoint_inputs :
    (unionSelectorToDisjoint K hn hm h F G hC (a := a) (b := b) ≫ (U).ι ≫ π₁ ≫ p₁ = kZ ≫ x₁) ∧
    (unionSelectorToDisjoint K hn hm h F G hC (a := a) (b := b) ≫ (U).ι ≫ π₂ ≫ p₂ = kZ ≫ x₂) := by
  have hFD := familyFiber_finite_discrete K h (F.disjointUnion G hC)
  let : Finite Z₀ := hFD.1
  let : DiscreteTopology Z₀ := hFD.2
  let : Finite (Z : Scheme) := Finite.of_injective Subtype.val Subtype.val_injective
  let : DiscreteTopology (Z : Scheme) := inferInstanceAs (DiscreteTopology {i : Z₀ // i ∈ Z})
  let e := (Z : Scheme).isoSpec
  let t := unionSelectorToDisjoint K hn hm h F G hC (a := a) (b := b)
  let R : Type u := Γ((Z : Scheme), ⊤)
  let : CommRing R := inferInstanceAs (CommRing Γ((Z : Scheme), ⊤))
  let baseAlg : Algebra K R := (Spec.preimage (e.inv ≫ kZ)).hom.toAlgebra
  let : Algebra K R := baseAlg
  have hbz : e.inv ≫ kZ = Spec.algebraMap K R := (Spec.map_preimage _).symm
  have ht : (e.inv ≫ t) ≫ isospectralPairDisjointOpenToBase K hn hm = Spec.algebraMap K R := by
    rw [Category.assoc, unionSelectorToDisjoint_toBase, hbz]
  have hu : (e.inv ≫ t) ≫ isospectralPairUnionHilbertMap K hn hm h = Spec.algebraMap K R ≫ x := by
    rw [Category.assoc, unionSelectorToDisjoint_toHilbert, ← Category.assoc, hbz]
  have hs (z : Spec (CommRingCat.of R)) : ((e.inv ≫ t) ≫ isospectralPairUnionOrderedMap K hn hm) z ∈
      orderedBlockSelectorOpen K n m a b := by
    rw [Category.assoc, unionSelectorToDisjoint_toOrdered, Scheme.Hom.comp_apply]
    exact (e.inv z).property
  obtain ⟨hl, hr⟩ := @isospectralPairHilbert_eq_fixed_of_selector K _ _ n m hn hm h R _ baseAlg
    F G hC a b ha hb (e.inv ≫ t) ht hu hs
  constructor <;> apply (cancel_epi e.inv).mp
  · simpa only [Category.assoc, ← hbz] using hl
  · simpa only [Category.assoc, ← hbz] using hr

/-- Separate the prescribed ordered labels back into the two fixed fibres. -/
def unionSelectorToProductFiber : (Z : Scheme) ⟶ Y :=
  pullback.lift
    (pullback.lift kZ (unionSelectorToDisjoint K hn hm h F G hC ≫ (U).ι ≫ π₁)
      (by simpa only [Category.assoc] using (unionSelectorToDisjoint_inputs K hn hm h F G hC ha hb).1.symm))
    (pullback.lift kZ (unionSelectorToDisjoint K hn hm h F G hC ≫ (U).ι ≫ π₂)
      (by simpa only [Category.assoc] using (unionSelectorToDisjoint_inputs K hn hm h F G hC ha hb).2.symm))
    (by simp only [isospectralFamilyFiberToField, pullback.lift_fst])

private theorem unionSelectorToProductFiber_toPair :
    unionSelectorToProductFiber K hn hm h F G hC ha hb ≫ productFiberToPair K hn hm F G =
      unionSelectorToDisjoint K hn hm h F G hC ≫ (U).ι := by
  apply pullback.hom_ext <;> simp only [Category.assoc, productFiberToPair, pullback.lift_fst,
    pullback.lift_snd, unionSelectorToProductFiber, pullback.lift_fst_assoc, pullback.lift_snd_assoc]

@[reassoc]
private theorem unionSelectorToProductFiber_toDisjoint :
    unionSelectorToProductFiber K hn hm h F G hC ha hb ≫ productFiberToDisjoint K hn hm F G hC =
      unionSelectorToDisjoint K hn hm h F G hC := by
  apply (cancel_mono (U).ι).mp
  simp only [Category.assoc, productFiberToDisjoint_ι, unionSelectorToProductFiber_toPair]

@[reassoc]
private theorem productFiberToUnionSelector_toDisjoint :
    productFiberToUnionSelector K hn hm h F G hC ha hb hab ≫ unionSelectorToDisjoint K hn hm h F G hC =
      productFiberToDisjoint K hn hm F G hC := by
  apply (cancel_mono ((isospectralDisjointBlockIso K hn hm h).hom ≫ (W).ι)).mp
  simp only [Category.assoc, unionSelectorToDisjoint_toSeparated_assoc, unionSelectorToSeparated_ι,
    productFiberToUnionSelector_ι_assoc, productFiberToUnion, pullback.lift_snd]

/-- The actual fibre over the fixed union, with its labels in the prescribed
standard blocks, is exactly the product of the actual component fibres. -/
def isospectralFixedUnionFiberBlockIso : Y ≅ (Z : Scheme) where
  hom := productFiberToUnionSelector K hn hm h F G hC ha hb hab
  inv := unionSelectorToProductFiber K hn hm h F G hC ha hb
  hom_inv_id := by
    apply pullback.hom_ext <;> apply pullback.hom_ext
    · simp only [Category.assoc, unionSelectorToProductFiber, pullback.lift_fst,
        productFiberToUnionSelector_ι_assoc, productFiberToUnion, pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, unionSelectorToProductFiber, pullback.lift_snd,
        productFiberToUnionSelector_toDisjoint_assoc, productFiberToDisjoint_ι_assoc,
        productFiberToPair, pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, unionSelectorToProductFiber, pullback.lift_snd_assoc, pullback.lift_fst,
        productFiberToUnionSelector_ι_assoc, productFiberToUnion, pullback.lift_fst, Category.id_comp]
      exact pullback.condition (f := isospectralFamilyFiberToField K hn F)
        (g := isospectralFamilyFiberToField K hm G)
    · simp only [Category.assoc, unionSelectorToProductFiber, pullback.lift_snd,
        productFiberToUnionSelector_toDisjoint_assoc, productFiberToDisjoint_ι_assoc,
        productFiberToPair, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (Z).ι).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, productFiberToUnionSelector_ι_assoc, productFiberToUnion,
        pullback.lift_fst, unionSelectorToProductFiber, pullback.lift_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, productFiberToUnionSelector_ι_assoc, productFiberToUnion,
        pullback.lift_snd, unionSelectorToProductFiber_toDisjoint_assoc,
        unionSelectorToDisjoint_toSeparated_assoc, unionSelectorToSeparated_ι, Category.id_comp]

/-- The first ordered projection under the fixed-fibre factorization is the
ordered projection of the first factor. -/
@[reassoc]
theorem isospectralFixedUnionFiberBlockIso_toFirstOrdered :
    (isospectralFixedUnionFiberBlockIso K hn hm h F G hC ha hb hab).hom ≫ (Z).ι ≫
      isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) ≫ orderedFirstBlockMap K n m =
    y₁ ≫ isospectralFamilyFiberToOrderedPoints K hn F := by
  simp only [isospectralFixedUnionFiberBlockIso, productFiberToUnionSelector_ι_assoc, productFiberToUnion,
    isospectralFamilyFiberToOrderedPoints, pullback.lift_snd_assoc, Category.assoc,
    isospectralDisjointBlockIso_hom_toOrderedPoints_assoc, orderedAppendMap_comp_orderedFirstBlockMap,
    isospectralPairToOrderedPoints_fst, productFiberToDisjoint_ι_assoc, productFiberToPair, pullback.lift_fst_assoc]

/-- The second ordered projection under the fixed-fibre factorization is the
ordered projection of the second factor. -/
@[reassoc]
theorem isospectralFixedUnionFiberBlockIso_toSecondOrdered :
    (isospectralFixedUnionFiberBlockIso K hn hm h F G hC ha hb hab).hom ≫ (Z).ι ≫
      isospectralFamilyFiberToOrderedPoints K h (F.disjointUnion G hC) ≫ orderedSecondBlockMap K n m =
    y₂ ≫ isospectralFamilyFiberToOrderedPoints K hm G := by
  simp only [isospectralFixedUnionFiberBlockIso, productFiberToUnionSelector_ι_assoc, productFiberToUnion,
    isospectralFamilyFiberToOrderedPoints, pullback.lift_snd_assoc, Category.assoc,
    isospectralDisjointBlockIso_hom_toOrderedPoints_assoc, orderedAppendMap_comp_orderedSecondBlockMap,
    isospectralPairToOrderedPoints_snd, productFiberToDisjoint_ι_assoc, productFiberToPair]

/-- The fixed-fibre factorization lies over the field of the Hilbert point. -/
@[reassoc]
theorem isospectralFixedUnionFiberBlockIso_toField :
    (isospectralFixedUnionFiberBlockIso K hn hm h F G hC ha hb hab).hom ≫ (Z).ι ≫
      isospectralFamilyFiberToField K h (F.disjointUnion G hC) = kY := by
  simp only [isospectralFixedUnionFiberBlockIso, productFiberToUnionSelector_ι_assoc, productFiberToUnion,
    isospectralFamilyFiberToField, pullback.lift_fst]

end QtSelection.Geometry.MonomialChart.Atlas
