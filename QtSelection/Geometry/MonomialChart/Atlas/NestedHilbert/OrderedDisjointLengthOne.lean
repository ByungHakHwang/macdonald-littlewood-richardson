import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedBlockFieldData
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedBlockFamilies

/-!
# Ordered nested block factorization for a single disjoint point

On the open where the last label is separated from all previous labels,
the larger ordered family is the disjoint union of the smaller ordered
family and the final point. The factorization is an isomorphism of the
actual open schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

local notation "hs" => Nat.succ_pos k
local notation "hl" => Nat.succ_pos (k + 1)
local notation "hpt" => Nat.one_pos
local notation "Y" => orderedNestedFirstScheme K k
local notation "sml" => orderedNestedFirstToSmall K k
local notation "big" => orderedNestedFirstToLarge K k
local notation "qₛ" => isospectralToHilbert K hs
local notation "qₗ" => isospectralToHilbert K hl
local notation "qₚ" => isospectralToHilbert K hpt
local notation "oₛ" => isospectralToOrderedPoints K hs
local notation "oₗ" => isospectralToOrderedPoints K hl
local notation "oₚ" => isospectralToOrderedPoints K hpt
local notation "bₛ" => isospectralToBase K hs
local notation "bₗ" => isospectralToBase K hl
local notation "bₚ" => isospectralToBase K hpt
local notation "pr" => orderedFirstBlockMap K (k + 1) 1
local notation "V" => isospectralBlocksSeparatedOpen (n := k + 1) (m := 1) K hl
local notation "D" => isospectralPairDisjointOpen K hs hpt
local notation "E" => isospectralDisjointBlockIso K hs hpt hl
local notation "left" => (Scheme.Opens.ι (D) ≫ pullback.fst bₛ bₚ)
local notation "right" => (Scheme.Opens.ι (D) ≫ pullback.snd bₛ bₚ)
local notation "joinBig" => isospectralPairDisjointUnion K hs hpt hl

/-- The ordered nested flags in which the last point is separated from the
preceding block of labels. -/
abbrev orderedNestedLengthOneSeparatedOpen : (Y).Opens := (big) ⁻¹ᵁ (V)

local notation "U" => orderedNestedLengthOneSeparatedOpen K k

variable [IsAlgClosed K]

private theorem joinBig_prefix : joinBig ≫ oₗ ≫ pr = left ≫ oₛ := by
  rw [← Category.assoc joinBig, isospectralPairDisjointUnion_toOrderedPoints]
  simp only [isospectralPairUnionOrderedMap, Category.assoc,
    orderedAppendMap_comp_orderedFirstBlockMap, isospectralPairToOrderedPoints_fst]

private theorem joinBig_overBase : left ≫ bₛ = joinBig ≫ bₗ := by
  calc
    _ = (left ≫ oₛ) ≫ orderedPointToBase K (k + 1) :=
      (congrArg (left ≫ ·) (isospectralToOrderedPoints_comp_toBase K hs)).symm.trans
        (Category.assoc _ _ _).symm
    _ = (joinBig ≫ oₗ) ≫ orderedPointToBase K (k + 2) := by
      rw [← joinBig_prefix K k]
      simp only [Category.assoc, orderedFirstBlockMap_comp_toBase]
    _ = _ := (Category.assoc _ _ _).trans
      (congrArg (joinBig ≫ ·) (isospectralToOrderedPoints_comp_toBase K hl))

private theorem disjointLengthOne_fieldFamilies
    {L : Type u} [Field L] [Algebra K L] (d : Spec (CommRingCat.of L) ⟶ (D : Scheme.{u}))
    (hd : d ≫ isospectralPairDisjointOpenToBase K hs hpt = Spec.algebraMap K L) :
    ∃ (A : AffineFamily PlaneVar L (k + 1)) (C : AffineFamily PlaneVar L 1)
      (hc : IsCoprime A.ideal C.ideal),
      (d ≫ left) ≫ qₛ = familyToFerrers (S := K) hs A ∧
      (d ≫ right) ≫ qₚ = familyToFerrers (S := K) hpt C ∧
      (d ≫ joinBig) ≫ qₗ = familyToFerrers (S := K) hl (A.disjointUnion C hc) := by
  obtain ⟨A, C, hc, hA, hC, hUnion⟩ := exists_disjointInputFamilies K hs hpt d hd hl
  refine ⟨A, C, hc, ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using hA
  · simpa only [Category.assoc] using hC
  · calc
      _ = d ≫ isospectralPairUnionHilbertMap K hs hpt hl :=
        (Category.assoc _ _ _).trans
          (congrArg (d ≫ ·) (isospectralPairDisjointUnion_toHilbert K hs hpt hl))
      _ = _ := (isospectralPairUnion_toHilbert K hs hpt d hl).symm.trans hUnion

private theorem joinContains (x : (D : Scheme.{u})) :
    (familyOfAffineHilbertPoint K (k + 2) ((geometricResiduePoint (D : Scheme.{u}) x ≫ joinBig) ≫ qₗ)).ideal ≤
      (familyOfAffineHilbertPoint K (k + 1) ((geometricResiduePoint (D : Scheme.{u}) x ≫ left) ≫ qₛ)).ideal := by
  let d := geometricResiduePoint (D : Scheme.{u}) x
  let L := AlgebraicClosure ((D : Scheme.{u}).residueField x)
  let _ : Algebra K L := affinePointAlgebra (d ≫ isospectralPairDisjointOpenToBase K hs hpt)
  have hd : d ≫ isospectralPairDisjointOpenToBase K hs hpt = Spec.algebraMap K L :=
    (affinePointAlgebra_map (d ≫ isospectralPairDisjointOpenToBase K hs hpt)).symm
  obtain ⟨A, C, hc, hA, _, hUnion⟩ := disjointLengthOne_fieldFamilies K k d hd
  rw [familyOfAffineHilbertPoint_eq_of_ferrers K k _ A hA.symm,
    familyOfAffineHilbertPoint_eq_of_ferrers K (k + 1) _ (A.disjointUnion C hc) hUnion.symm,
    AffineFamily.disjointUnion_ideal]
  exact inf_le_left

private def lengthOneJoin : (D : Scheme.{u}) ⟶ Y :=
  orderedNestedFirstGeometricLift K k (left) (joinBig) (joinBig_overBase K k)
    (joinBig_prefix K k).symm (joinContains K k)

private theorem lengthOneJoin_toLarge : lengthOneJoin K k ≫ big = joinBig :=
  orderedNestedFirstGeometricLift_toLarge K k (left) (joinBig) (joinBig_overBase K k)
    (joinBig_prefix K k).symm (joinContains K k)

private theorem lengthOneJoin_toSmall : lengthOneJoin K k ≫ sml = left :=
  orderedNestedFirstGeometricLift_toSmall K k (left) (joinBig) (joinBig_overBase K k)
    (joinBig_prefix K k).symm (joinContains K k)

private theorem lengthOneDisjointUnion_eq_iso : joinBig = (E).hom ≫ (V).ι :=
  (isospectralPairDisjointUnionToSeparatedOpen_comp_ι K hs hpt hl).symm

private theorem lengthOneJoin_range : Set.range (lengthOneJoin K k) ⊆ Set.range (U).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change big (lengthOneJoin K k x) ∈ V
  rw [← Scheme.Hom.comp_apply, lengthOneJoin_toLarge, lengthOneDisjointUnion_eq_iso, Scheme.Hom.comp_apply]
  exact ((E).hom x).property

/-- Unite the separated pair and retain its first member as the smaller flag member. -/
def orderedNestedLengthOneJoin : (D : Scheme.{u}) ⟶ (U : Scheme.{u}) :=
  IsOpenImmersion.lift (U).ι (lengthOneJoin K k) (lengthOneJoin_range K k)

private theorem orderedNestedLengthOneJoin_comp_ι : orderedNestedLengthOneJoin K k ≫ (U).ι = lengthOneJoin K k :=
  IsOpenImmersion.lift_fac _ _ _

private def restrictedLarge : (U : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
  (big).resLE (V) (U) le_rfl

/-- Split the larger member of a separated flag into its prefix family and last point. -/
def orderedNestedLengthOneSplit : (U : Scheme.{u}) ⟶ (D : Scheme.{u}) :=
  restrictedLarge K k ≫ (E).inv

@[reassoc]
theorem orderedNestedLengthOneSplit_toLarge :
    orderedNestedLengthOneSplit K k ≫ joinBig = (U).ι ≫ big := by
  change (restrictedLarge K k ≫ (E).inv) ≫ joinBig = _
  rw [lengthOneDisjointUnion_eq_iso, Category.assoc, Iso.inv_hom_id_assoc]
  exact Scheme.Hom.resLE_comp_ι _ _

private theorem disjointLengthOne_fieldSmall
    {L : Type u} [Field L] [IsAlgClosed L]
    (d : Spec (CommRingCat.of L) ⟶ (D : Scheme.{u}))
    (z : Spec (CommRingCat.of L) ⟶ Y)
    (hBig : d ≫ joinBig = z ≫ big) : d ≫ left = z ≫ sml := by
  let _ : Algebra K L := affinePointAlgebra (d ≫ isospectralPairDisjointOpenToBase K hs hpt)
  have hd : d ≫ isospectralPairDisjointOpenToBase K hs hpt = Spec.algebraMap K L :=
    (affinePointAlgebra_map (d ≫ isospectralPairDisjointOpenToBase K hs hpt)).symm
  obtain ⟨A, C, hAC, hA, hC, hUnion⟩ := disjointLengthOne_fieldFamilies K k d hd
  let a := d ≫ left
  let c := d ≫ right
  let f := z ≫ sml
  have ha : a ≫ bₛ = Spec.algebraMap K L := by
    simpa only [a, Category.assoc, isospectralPairDisjointOpenToBase, isospectralPairToBase] using hd
  have hc : c ≫ bₚ = Spec.algebraMap K L := by
    calc
      _ = d ≫ (D).ι ≫ pullback.snd bₛ bₚ ≫ bₚ := by simp only [c, Category.assoc]
      _ = d ≫ (D).ι ≫ pullback.fst bₛ bₚ ≫ bₛ :=
        congrArg (fun v ↦ d ≫ (D).ι ≫ v) (pullback.condition (f := bₛ) (g := bₚ)).symm
      _ = _ := hd
  have hOrd : a ≫ oₛ = f ≫ oₛ := by
    calc
      _ = (d ≫ joinBig) ≫ oₗ ≫ pr :=
        (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (joinBig_prefix K k).symm).trans
          (Category.assoc _ _ _).symm)
      _ = (z ≫ big) ≫ oₗ ≫ pr := congrArg (· ≫ oₗ ≫ pr) hBig
      _ = _ :=
        (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (orderedNestedFirstToLarge_prefix K k)).trans
          (Category.assoc _ _ _).symm)
  have hf : f ≫ bₛ = Spec.algebraMap K L := by
    calc
      _ = (f ≫ oₛ) ≫ orderedPointToBase K (k + 1) :=
        (congrArg (f ≫ ·) (isospectralToOrderedPoints_comp_toBase K hs).symm).trans
          (Category.assoc _ _ _).symm
      _ = (a ≫ oₛ) ≫ orderedPointToBase K (k + 1) := congrArg (· ≫ orderedPointToBase K _) hOrd.symm
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (isospectralToOrderedPoints_comp_toBase K hs)).trans ha)
  have orderedOverBase {r : ℕ} (hr : 0 < r) (v : Spec (CommRingCat.of L) ⟶ isospectralHilbertScheme K hr)
      (hv : v ≫ isospectralToBase K hr = Spec.algebraMap K L) :
      (v ≫ isospectralToOrderedPoints K hr) ≫ orderedPointToBase K r = Spec.algebraMap K L :=
    (Category.assoc _ _ _).trans
      ((congrArg (v ≫ ·) (isospectralToOrderedPoints_comp_toBase K hr)).trans hv)
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base K (a ≫ oₛ) (orderedOverBase hs a ha)
  obtain ⟨q, hq⟩ := exists_orderedPointOf_eq_of_over_base K (c ≫ oₚ) (orderedOverBase hpt c hc)
  let F := familyOfAffineHilbertPoint K (k + 1) (f ≫ qₛ)
  have hF : familyToFerrers (S := K) hs F = f ≫ qₛ :=
    familyOfAffineHilbertPoint_classifies K (k + 1) (f ≫ qₛ) ((Category.assoc _ _ _).trans hf)
  have hSep := (isCoprime_iff_crossSeparated_of_isospectralPoints hs hpt A C p q a c hA hC hp hq).mp hAC
  have hFC : IsCoprime F.ideal C.ideal :=
    (isCoprime_iff_crossSeparated_of_isospectralPoints hs hpt F C p q f c hF.symm hC
      (hOrd.symm.trans hp) hq).mpr hSep
  have hU : familyOfAffineHilbertPoint K (k + 2) ((z ≫ big) ≫ qₗ) = A.disjointUnion C hAC :=
    familyOfAffineHilbertPoint_eq_of_ferrers K (k + 1) _ _ (hUnion.symm.trans (congrArg (· ≫ qₗ) hBig))
  have hIdeal : A.ideal ⊓ C.ideal ≤ F.ideal := by
    have h := orderedNestedFirst_geometric_containment K k z
    rw [hU, AffineFamily.disjointUnion_ideal] at h
    exact h
  let B : AffineFamily PlaneVar L 0 := AffineFamily.empty
  have hB : B.ideal = ⊤ := AffineFamily.ideal_eq_top_of_length_zero B
  have hBA : IsCoprime B.ideal A.ideal :=
    Ideal.isCoprime_iff_sup_eq.mpr (by rw [hB, top_sup_eq])
  obtain ⟨hFA, _⟩ := nested_ideals_block_containment F B A C hFC hBA
    (by rw [hB, inf_top_eq]; exact hIdeal)
  apply isospectral_hom_ext K hs
  · exact hA.trans ((congrArg (familyToFerrers (S := K) hs) hFA.symm).trans hF)
  · exact hOrd

/-- Splitting retains the smaller member of the original nested flag. -/
@[reassoc]
theorem orderedNestedLengthOneSplit_toSmall :
    orderedNestedLengthOneSplit K k ≫ left = (U).ι ≫ sml := by
  let : IsReduced (U : Scheme.{u}) := isReduced_of_isOpenImmersion (U).ι
  have hOrd : (orderedNestedLengthOneSplit K k ≫ left) ≫ oₛ = ((U).ι ≫ sml) ≫ oₛ := by
    calc
      _ = (orderedNestedLengthOneSplit K k ≫ joinBig) ≫ oₗ ≫ pr :=
        (Category.assoc _ _ _).trans
          ((congrArg (orderedNestedLengthOneSplit K k ≫ ·) (joinBig_prefix K k).symm).trans
            (Category.assoc _ _ _).symm)
      _ = ((U).ι ≫ big) ≫ oₗ ≫ pr := congrArg (· ≫ oₗ ≫ pr) (orderedNestedLengthOneSplit_toLarge K k)
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg ((U).ι ≫ ·) (orderedNestedFirstToLarge_prefix K k)).trans (Category.assoc _ _ _).symm)
  apply hom_ext_of_geometricResiduePoint (bₛ)
  · let s := orderedNestedLengthOneSplit K k ≫ left
    let t := (U).ι ≫ sml
    calc
      _ = (s ≫ oₛ) ≫ orderedPointToBase K (k + 1) :=
        (congrArg (s ≫ ·) (isospectralToOrderedPoints_comp_toBase K hs).symm).trans
          (Category.assoc _ _ _).symm
      _ = (t ≫ oₛ) ≫ orderedPointToBase K (k + 1) := congrArg (· ≫ orderedPointToBase K _) hOrd
      _ = _ := (Category.assoc _ _ _).trans
        (congrArg (t ≫ ·) (isospectralToOrderedPoints_comp_toBase K hs))
  · intro x
    let z := geometricResiduePoint (U : Scheme.{u}) x
    have h : (z ≫ orderedNestedLengthOneSplit K k) ≫ joinBig = (z ≫ (U).ι) ≫ big :=
      (Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (orderedNestedLengthOneSplit_toLarge K k)).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((disjointLengthOne_fieldSmall K k (z ≫ orderedNestedLengthOneSplit K k) (z ≫ (U).ι) h).trans
        (Category.assoc _ _ _))

/-- The actual ordered nested separated open factors into the disjoint open
of the ordered prefix and its distinguished length-one member. -/
def orderedNestedDisjointLengthOneIso : (U : Scheme.{u}) ≅ (D : Scheme.{u}) where
  hom := orderedNestedLengthOneSplit K k
  inv := orderedNestedLengthOneJoin K k
  hom_inv_id := by
    apply (cancel_mono (U).ι).mp
    rw [Category.assoc, orderedNestedLengthOneJoin_comp_ι, Category.id_comp]
    apply orderedNestedFirst_hom_ext_of_small_large K k
    · rw [Category.assoc, lengthOneJoin_toSmall, orderedNestedLengthOneSplit_toSmall]
    · rw [Category.assoc, lengthOneJoin_toLarge, orderedNestedLengthOneSplit_toLarge]
  inv_hom_id := by
    let : Mono (joinBig) := by rw [lengthOneDisjointUnion_eq_iso]; infer_instance
    apply (cancel_mono (joinBig)).mp
    rw [Category.assoc, orderedNestedLengthOneSplit_toLarge, ← Category.assoc,
      orderedNestedLengthOneJoin_comp_ι, lengthOneJoin_toLarge, Category.id_comp]

/-- Over this open, forgetting the smaller family is itself an isomorphism
onto the separated open of the larger isospectral scheme. -/
def orderedNestedDisjointLengthOneToLargeIso : (U : Scheme.{u}) ≅ (V : Scheme.{u}) :=
  orderedNestedDisjointLengthOneIso K k ≪≫ (E)

/-- The isomorphism to the larger separated open is the actual larger projection. -/
@[reassoc]
theorem orderedNestedDisjointLengthOneToLargeIso_comp_ι :
    (orderedNestedDisjointLengthOneToLargeIso K k).hom ≫ (V).ι = (U).ι ≫ big :=
  (Category.assoc _ _ _).trans
    ((congrArg (orderedNestedLengthOneSplit K k ≫ ·) (lengthOneDisjointUnion_eq_iso K k).symm).trans
      (orderedNestedLengthOneSplit_toLarge K k))

end QtSelection.Geometry.MonomialChart.Atlas
