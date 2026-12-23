import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleDistinct

/-!
# Field-valued data of the ordered Hilbert triple
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open CycleForm Representable
open QuadraticChart (PlaneVar)

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The first isospectral input of the ordered triple. -/
abbrev orderedUnionTripleToLeftInput : orderedUnionTriple K hn hm h ⟶ isospectralHilbertScheme K hn :=
  orderedUnionTripleToInput K hn hm h ≫ pullback.fst (isospectralToBase K hn) (isospectralToBase K hm)

/-- The second isospectral input of the ordered triple. -/
abbrev orderedUnionTripleToRightInput : orderedUnionTriple K hn hm h ⟶ isospectralHilbertScheme K hm :=
  orderedUnionTripleToInput K hn hm h ≫ pullback.snd (isospectralToBase K hn) (isospectralToBase K hm)

/-- The coefficient-base morphism of the ordered triple. -/
abbrev orderedUnionTripleToBase : orderedUnionTriple K hn hm h ⟶ Spec (CommRingCat.of K) :=
  orderedUnionTripleToOutput K hn hm h ≫ isospectralToBase K h

private theorem orderedUnionTripleToOrdered_comp_base :
    orderedUnionTripleToOrdered K hn hm h ≫ orderedPointToBase K (n + m) =
      orderedUnionTripleToBase K hn hm h := by
  rw [orderedUnionTripleToOrdered_eq_output, Category.assoc, isospectralToOrderedPoints_comp_toBase]

@[reassoc]
theorem orderedUnionTripleToLeftInput_comp_toBase :
    orderedUnionTripleToLeftInput K hn hm h ≫ isospectralToBase K hn =
      orderedUnionTripleToBase K hn hm h := by
  let i := orderedUnionTripleToInput K hn hm h
  calc
    _ = i ≫ (pullback.fst (isospectralToBase K hn) (isospectralToBase K hm) ≫
      isospectralToBase K hn) := Category.assoc ..
    _ = i ≫ (isospectralPairAppend K hn hm ≫ orderedPointToBase K (n + m)) :=
      congrArg (i ≫ ·) (isospectralPairAppend_over_base K hn hm).symm
    _ = orderedUnionTripleToOrdered K hn hm h ≫ orderedPointToBase K (n + m) :=
      (Category.assoc ..).symm
    _ = _ := orderedUnionTripleToOrdered_comp_base K hn hm h

@[reassoc]
theorem orderedUnionTripleToRightInput_comp_toBase :
    orderedUnionTripleToRightInput K hn hm h ≫ isospectralToBase K hm =
      orderedUnionTripleToBase K hn hm h := by
  let i := orderedUnionTripleToInput K hn hm h
  calc
    _ = i ≫ (pullback.snd (isospectralToBase K hn) (isospectralToBase K hm) ≫
      isospectralToBase K hm) := Category.assoc ..
    _ = i ≫ (pullback.fst (isospectralToBase K hn) (isospectralToBase K hm) ≫
      isospectralToBase K hn) := congrArg (i ≫ ·) (pullback.condition
        (f := isospectralToBase K hn) (g := isospectralToBase K hm)).symm
    _ = orderedUnionTripleToLeftInput K hn hm h ≫ isospectralToBase K hn :=
      (Category.assoc ..).symm
    _ = _ := orderedUnionTripleToLeftInput_comp_toBase K hn hm h

@[reassoc]
theorem orderedUnionTripleToAmbient_comp_output_toBase :
    orderedUnionTripleToAmbient K hn hm h ≫
        pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) ≫ ferrersToBase K h =
      orderedUnionTripleToBase K hn hm h := by
  calc
    _ = (orderedUnionTripleToAmbient K hn hm h ≫
        pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h)) ≫ ferrersToBase K h :=
      (Category.assoc ..).symm
    _ = (orderedUnionTripleToOutput K hn hm h ≫ isospectralToHilbert K h) ≫ ferrersToBase K h :=
      congrArg (· ≫ ferrersToBase K h) (orderedUnionTripleToAmbient_snd K hn hm h)
    _ = _ := Category.assoc ..

variable {L : Type u} [Field L] [Algebra K L]

private theorem exists_isospectralFieldData {r : ℕ} (hr : 0 < r)
    (z : Spec (CommRingCat.of L) ⟶ isospectralHilbertScheme K hr)
    (hz : z ≫ isospectralToBase K hr = Spec.algebraMap K L) :
    ∃ (F : AffineFamily PlaneVar L r) (p : OrderedLabel.{u} r → L × L),
      z ≫ isospectralToHilbert K hr = familyToFerrers (S := K) hr F ∧
      z ≫ isospectralToOrderedPoints K hr = orderedPointOf K p ∧
      planeFamilyForm F = orderedPointForm p := by
  have hFamilyBase : (z ≫ isospectralToHilbert K hr) ≫ ferrersToBase K hr = Spec.algebraMap K L :=
    (Category.assoc ..).trans hz
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hr (z ≫ isospectralToHilbert K hr) hFamilyBase
  have hOrderedBase : (z ≫ isospectralToOrderedPoints K hr) ≫ orderedPointToBase K r =
      Spec.algebraMap K L := by
    rw [Category.assoc, isospectralToOrderedPoints_comp_toBase, hz]
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base K _ hOrderedBase
  exact ⟨F, p, hF.symm, hp, (hasIsospectralLift_family_iff K hr F p).mp ⟨z, hF.symm, hp⟩⟩

private theorem orderedTripleFieldPoint_append
    (z : Spec (CommRingCat.of L) ⟶ orderedUnionTriple K hn hm h)
    (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L)
    (hp : (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToOrderedPoints K hn =
      orderedPointOf K p)
    (hq : (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToOrderedPoints K hm =
      orderedPointOf K q) :
    (z ≫ orderedUnionTripleToOutput K hn hm h) ≫ isospectralToOrderedPoints K h =
      orderedPointOf K (orderedAppend p q) := by
  have hBase : orderedPointOf K p ≫ orderedPointToBase K n =
      orderedPointOf K q ≫ orderedPointToBase K m := by simp
  let a := z ≫ orderedUnionTripleToInput K hn hm h ≫ isospectralPairToOrderedPoints K hn hm
  have ha : a = pullback.lift (orderedPointOf K p) (orderedPointOf K q) hBase := by
    apply pullback.hom_ext
    · simpa only [a, Category.assoc, isospectralPairToOrderedPoints_fst, pullback.lift_fst] using hp
    · simpa only [a, Category.assoc, isospectralPairToOrderedPoints_snd, pullback.lift_snd] using hq
  rw [Category.assoc, ← orderedUnionTripleToOrdered_eq_output]
  have hA : z ≫ orderedUnionTripleToOrdered K hn hm h = a ≫ orderedAppendMap K n m := by
    simp only [a, orderedUnionTripleToOrdered, isospectralPairAppend, Category.assoc]
  rw [hA, ha, pullback_lift_orderedPoints_comp_orderedAppendMap]

/-- A point of the actual ordered union triple over the coefficient base
determines the three plane families and the two input label lists. The output
cycle is the appended list with its full multiplicities. -/
theorem exists_orderedUnionTripleFieldData
    (z : Spec (CommRingCat.of L) ⟶ orderedUnionTriple K hn hm h)
    (hz : z ≫ orderedUnionTripleToBase K hn hm h = Spec.algebraMap K L) :
    ∃ (F : AffineFamily PlaneVar L n) (G : AffineFamily PlaneVar L m)
      (H : AffineFamily PlaneVar L (n + m)) (p : OrderedLabel.{u} n → L × L)
      (q : OrderedLabel.{u} m → L × L),
      (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToHilbert K hn =
        familyToFerrers (S := K) hn F ∧
      (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToHilbert K hm =
        familyToFerrers (S := K) hm G ∧
      (z ≫ orderedUnionTripleToOutput K hn hm h) ≫ isospectralToHilbert K h =
        familyToFerrers (S := K) h H ∧
      (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToOrderedPoints K hn = orderedPointOf K p ∧
      (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToOrderedPoints K hm = orderedPointOf K q ∧
      (z ≫ orderedUnionTripleToOutput K hn hm h) ≫ isospectralToOrderedPoints K h =
        orderedPointOf K (orderedAppend p q) ∧
      planeFamilyForm F = orderedPointForm p ∧ planeFamilyForm G = orderedPointForm q ∧
      planeFamilyForm H = orderedPointForm (orderedAppend p q) := by
  have hLeft : (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToBase K hn =
      Spec.algebraMap K L := by
    rw [Category.assoc, orderedUnionTripleToLeftInput_comp_toBase, hz]
  have hRight : (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToBase K hm =
      Spec.algebraMap K L := by
    rw [Category.assoc, orderedUnionTripleToRightInput_comp_toBase, hz]
  obtain ⟨F, p, hF, hp, hFormF⟩ := exists_isospectralFieldData K hn _ hLeft
  obtain ⟨G, q, hG, hq, hFormG⟩ := exists_isospectralFieldData K hm _ hRight
  let zo := z ≫ orderedUnionTripleToOutput K hn hm h
  have ht : (zo ≫ isospectralToHilbert K h) ≫ ferrersToBase K h = Spec.algebraMap K L := by
    rw [Category.assoc]
    change (z ≫ orderedUnionTripleToOutput K hn hm h) ≫ isospectralToBase K h = _
    exact (Category.assoc ..).trans hz
  obtain ⟨H, hH⟩ := exists_familyToFerrers_eq h _ ht
  have hout := orderedTripleFieldPoint_append K hn hm h z p q hp hq
  exact ⟨F, G, H, p, q, hF, hG, hH.symm, hp, hq, hout, hFormF, hFormG,
    (hasIsospectralLift_family_iff K h H (orderedAppend p q)).mp ⟨zo, hH.symm, hout⟩⟩

end QtSelection.Geometry.MonomialChart.Atlas
