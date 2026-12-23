import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedBlockFieldData

/-!
# Union of an ordered block with a separated ordered flag
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u


variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) (k : ℕ)

local notation "r₁" => Nat.succ_pos k
local notation "r₂" => Nat.succ_pos (k + 1)
local notation "h₁" => Nat.add_pos_left hn (k + 1)
local notation "h₂" => Nat.add_pos_left hn (k + 2)
local notation "sml" => orderedNestedFirstToSmall K k
local notation "big" => orderedNestedFirstToLarge K k
local notation "bL" => isospectralToBase K hn
local notation "bR" => (big ≫ isospectralToBase K r₂)
local notation "PO" => orderedNestedBlockProductOpen K hn k
local notation "P" => (PO : Scheme)
local notation "YO" => orderedNestedBlocksSeparatedOpen K hn k
local notation "Y" => orderedNestedFirstScheme K (n + k)
local notation "s₁" => orderedNestedBlockProductOpenToSmallerPair K hn k
local notation "s₂" => orderedNestedBlockProductOpenToLargerPair K hn k
local notation "U₁" => isospectralBlocksSeparatedOpen K h₁
local notation "U₂" => isospectralBlocksSeparatedOpen K h₂
local notation "e₁" => isospectralDisjointBlockIso K hn r₁ h₁
local notation "e₂" => isospectralDisjointBlockIso K hn r₂ h₂

instance orderedNestedBlockProduct_isReduced :
    IsReduced (orderedNestedBlockProduct K hn k) :=
  isReduced_pullback_of_locallyOfFiniteType bL bR

instance orderedNestedBlockProductOpen_isReduced : IsReduced P :=
  isReduced_of_isOpenImmersion (PO).ι

/-- The smaller ordered union on the separated product of flags. -/
def orderedNestedBlockUnionSmall : P ⟶ isospectralHilbertScheme K h₁ :=
  s₁ ≫ (e₁).hom ≫ (U₁).ι

/-- The larger ordered union on the separated product of flags. -/
def orderedNestedBlockUnionLarge : P ⟶ isospectralHilbertScheme K h₂ :=
  s₂ ≫ (e₂).hom ≫ (U₂).ι

local notation "f₁" => orderedNestedBlockUnionSmall K hn k
local notation "f₂" => orderedNestedBlockUnionLarge K hn k
local notation "ord₁" => isospectralToOrderedPoints K h₁
local notation "ord₂" => isospectralToOrderedPoints K h₂
local notation "pre" => orderedFirstBlockMap K (n + (k + 1)) 1

@[reassoc]
theorem orderedNestedBlockUnionSmall_toOrdered :
    f₁ ≫ ord₁ = (PO).ι ≫ orderedNestedBlockProductToSmallerPair K hn k ≫ isospectralPairAppendedPoints K hn r₁ := by
  simp only [orderedNestedBlockUnionSmall, Category.assoc, isospectralDisjointBlockIso_hom_toOrderedPoints,
    orderedNestedBlockProductOpenToSmallerPair_comp_ι_assoc]

@[reassoc]
theorem orderedNestedBlockUnionLarge_toOrdered :
    f₂ ≫ ord₂ = (PO).ι ≫ orderedNestedBlockProductToLargerPair K hn k ≫ isospectralPairAppendedPoints K hn r₂ := by
  simp only [orderedNestedBlockUnionLarge, Category.assoc, isospectralDisjointBlockIso_hom_toOrderedPoints,
    orderedNestedBlockProductOpenToLargerPair_comp_ι_assoc]

theorem orderedNestedBlockUnion_order_prefix : f₂ ≫ ord₂ ≫ pre = f₁ ≫ ord₁ := by
  rw [← Category.assoc f₂, orderedNestedBlockUnionLarge_toOrdered, orderedNestedBlockUnionSmall_toOrdered]
  simpa only [Category.assoc] using
    congrArg ((PO).ι ≫ ·) (orderedNestedBlockProduct_order_prefix K hn k)

private theorem orderedNestedBlockUnion_overBase :
    f₁ ≫ isospectralToBase K h₁ = f₂ ≫ isospectralToBase K h₂ := by
  calc
    _ = (f₁ ≫ ord₁) ≫ orderedPointToBase K (n + (k + 1)) :=
      (congrArg (f₁ ≫ ·) (isospectralToOrderedPoints_comp_toBase K h₁)).symm.trans (Category.assoc _ _ _).symm
    _ = (f₂ ≫ ord₂ ≫ pre) ≫ orderedPointToBase K (n + (k + 1)) :=
      congrArg (· ≫ orderedPointToBase K (n + (k + 1))) (orderedNestedBlockUnion_order_prefix K hn k).symm
    _ = f₂ ≫ ord₂ ≫ orderedPointToBase K (n + (k + 2)) :=
      (Category.assoc _ _ _).trans (congrArg (f₂ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (ord₂ ≫ ·)
          (orderedFirstBlockMap_comp_toBase K (n + (k + 1)) 1))))
    _ = _ := congrArg (f₂ ≫ ·) (isospectralToOrderedPoints_comp_toBase K h₂)

private theorem orderedNestedBlockUnion_fieldContainment
    {L : Type u} [Field L] (z : Spec (CommRingCat.of L) ⟶ P) :
    (familyOfAffineHilbertPoint K (n + (k + 2)) ((z ≫ f₂) ≫ isospectralToHilbert K h₂)).ideal ≤
      (familyOfAffineHilbertPoint K (n + (k + 1)) ((z ≫ f₁) ≫ isospectralToHilbert K h₁)).ideal := by
  let x₁ := z ≫ s₁
  let x₂ := z ≫ s₂
  let pr := z ≫ (PO).ι ≫ pullback.fst bL bR
  let fl := z ≫ (PO).ι ≫ pullback.snd bL bR
  have hLeft₁ : orderedBlockFirstInput K hn r₁ x₁ = pr := by
    simp only [orderedBlockFirstInput, x₁, Category.assoc, orderedNestedBlockProductOpenToSmallerPair_comp_ι_assoc,
      orderedNestedBlockProductToSmallerPair_fst, pr]
  have hLeft₂ : orderedBlockFirstInput K hn r₂ x₂ = pr := by
    simp only [orderedBlockFirstInput, x₂, Category.assoc, orderedNestedBlockProductOpenToLargerPair_comp_ι_assoc,
      orderedNestedBlockProductToLargerPair_fst, pr]
  have hRight₁ : orderedBlockSecondInput K hn r₁ x₁ = fl ≫ sml := by
    simp only [orderedBlockSecondInput, x₁, Category.assoc, orderedNestedBlockProductOpenToSmallerPair_comp_ι_assoc,
      orderedNestedBlockProductToSmallerPair_snd, fl]
  have hRight₂ : orderedBlockSecondInput K hn r₂ x₂ = fl ≫ big := by
    simp only [orderedBlockSecondInput, x₂, Category.assoc, orderedNestedBlockProductOpenToLargerPair_comp_ι_assoc,
      orderedNestedBlockProductToLargerPair_snd, fl]
  let _ : Algebra K L := affinePointAlgebra (pr ≫ bL)
  have hBase : pr ≫ bL = Spec.algebraMap K L := (affinePointAlgebra_map (pr ≫ bL)).symm
  have hBase₁ : x₁ ≫ isospectralPairDisjointOpenToBase K hn r₁ = Spec.algebraMap K L :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ bL) hLeft₁).trans hBase)
  have hBase₂ : x₂ ≫ isospectralPairDisjointOpenToBase K hn r₂ = Spec.algebraMap K L :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ bL) hLeft₂).trans hBase)
  obtain ⟨A, B, hAB, hA, hB, hF⟩ := exists_disjointInputFamilies K hn r₁ x₁ hBase₁ h₁
  obtain ⟨A', C, hAC, hA', hC, hG⟩ := exists_disjointInputFamilies K hn r₂ x₂ hBase₂ h₂
  rw [hLeft₁] at hA
  rw [hLeft₂] at hA'
  have hAA' : A = A' := familyToFerrers_injective (S := K) hn (hA.symm.trans hA')
  rw [hRight₁] at hB
  rw [hRight₂] at hC
  have hBC : C.ideal ≤ B.ideal := by
    have h := orderedNestedFirst_geometric_containment K k fl
    rwa [familyOfAffineHilbertPoint_eq_of_ferrers K k _ _ hB.symm,
      familyOfAffineHilbertPoint_eq_of_ferrers K (k + 1) _ _ hC.symm] at h
  have hF' : (z ≫ f₁) ≫ isospectralToHilbert K h₁ =
      familyToFerrers (S := K) h₁ (A.disjointUnion B hAB) := by
    simpa only [orderedNestedBlockUnionSmall, Category.assoc, isospectralDisjointBlockIso_hom_toHilbert,
      isospectralPairUnion_toHilbert, x₁] using hF
  have hG' : (z ≫ f₂) ≫ isospectralToHilbert K h₂ =
      familyToFerrers (S := K) h₂ (A'.disjointUnion C hAC) := by
    simpa only [orderedNestedBlockUnionLarge, Category.assoc, isospectralDisjointBlockIso_hom_toHilbert,
      isospectralPairUnion_toHilbert, x₂] using hG
  have hSmall := familyOfAffineHilbertPoint_eq_of_ferrers K (n + k) _ _ hF'.symm
  have hLarge := familyOfAffineHilbertPoint_eq_of_ferrers K (n + k + 1) _ _ hG'.symm
  change (familyOfAffineHilbertPoint K (n + (k + 2)) ((z ≫ f₂) ≫ isospectralToHilbert K h₂)).ideal ≤
    (familyOfAffineHilbertPoint K (n + (k + 1)) ((z ≫ f₁) ≫ isospectralToHilbert K h₁)).ideal
  rw [show familyOfAffineHilbertPoint K (n + (k + 1)) ((z ≫ f₁) ≫ isospectralToHilbert K h₁) =
      A.disjointUnion B hAB from hSmall,
    show familyOfAffineHilbertPoint K (n + (k + 2)) ((z ≫ f₂) ≫ isospectralToHilbert K h₂) =
      A'.disjointUnion C hAC from hLarge,
    AffineFamily.disjointUnion_ideal, AffineFamily.disjointUnion_ideal, ← hAA']
  exact inf_le_inf_left _ hBC

/-- Union of the disjoint unchanged block and ordered flag, as a morphism
to the full actual ordered nested scheme. -/
def orderedNestedBlockUnion : P ⟶ Y :=
  orderedNestedFirstGeometricLift K (n + k) f₁ f₂ (orderedNestedBlockUnion_overBase K hn k)
    (orderedNestedBlockUnion_order_prefix K hn k).symm
    (fun x ↦ orderedNestedBlockUnion_fieldContainment K hn k (geometricResiduePoint P x))

@[reassoc]
theorem orderedNestedBlockUnion_toLarge :
    orderedNestedBlockUnion K hn k ≫ orderedNestedFirstToLarge K (n + k) = f₂ :=
  orderedNestedFirstGeometricLift_toLarge K (n + k) _ _ _ _ _

@[reassoc]
theorem orderedNestedBlockUnion_toSmall :
    orderedNestedBlockUnion K hn k ≫ orderedNestedFirstToSmall K (n + k) = f₁ :=
  orderedNestedFirstGeometricLift_toSmall K (n + k) _ _ _ _ _

/-- The image of the ordered nested union lies over the separated open. -/
def orderedNestedBlockUnionToSeparatedOpen : P ⟶ (YO : Scheme) :=
  IsOpenImmersion.lift (YO).ι (orderedNestedBlockUnion K hn k) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (orderedNestedBlockUnion K hn k ≫ orderedNestedFirstToLarge K (n + k) ≫ ord₂) x ∈ orderedBlocksSeparatedOpen K n (k + 2)
    rw [orderedNestedBlockUnion_toLarge_assoc, orderedNestedBlockUnionLarge_toOrdered]
    exact x.property)

@[reassoc (attr := simp)]
theorem orderedNestedBlockUnionToSeparatedOpen_comp_ι :
    orderedNestedBlockUnionToSeparatedOpen K hn k ≫ (YO).ι = orderedNestedBlockUnion K hn k :=
  IsOpenImmersion.lift_fac _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
