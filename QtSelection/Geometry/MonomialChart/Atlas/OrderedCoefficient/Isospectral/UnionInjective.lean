import QtSelection.Geometry.GeometricPoints
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Separated

/-!
# Cancellation for the ordered disjoint union

Over an algebraically closed field the two blocks of the ordered support
recover the component families uniquely. Separatedness promotes the resulting
cancellation statement to maps from arbitrary reduced schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

@[reassoc]
theorem comp_isospectralPairUnionToSeparatedOpen {T R : Scheme.{u}} [IsReduced T] [IsReduced R]
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) (r : R ⟶ T) (h : 0 < n + m) :
    r ≫ isospectralPairUnionToSeparatedOpen S hn hm a h =
      isospectralPairUnionToSeparatedOpen S hn hm (r ≫ a) h := by
  apply (cancel_mono (isospectralBlocksSeparatedOpen S h).ι).mp
  simp only [Category.assoc, isospectralPairUnionToSeparatedOpen_comp_ι]
  apply isospectral_hom_ext S h <;>
    simp only [Category.assoc, isospectralPairUnion_toHilbert, isospectralPairUnion_toOrderedPoints]

private abbrev firstIsospectralInput {T : Scheme.{u}}
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) : T ⟶ isospectralHilbertScheme S hn :=
  a ≫ (isospectralPairDisjointOpen S hn hm).ι ≫ pullback.fst _ _

private abbrev secondIsospectralInput {T : Scheme.{u}}
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) : T ⟶ isospectralHilbertScheme S hm :=
  a ≫ (isospectralPairDisjointOpen S hn hm).ι ≫ pullback.snd _ _

private theorem exists_disjointInputFamilies {K : Type u} [Field K] [Algebra S K]
    (a : Spec (CommRingCat.of K) ⟶ (isospectralPairDisjointOpen S hn hm : Scheme))
    (ha : a ≫ isospectralPairDisjointOpenToBase S hn hm = Spec.algebraMap S K)
    (h : 0 < n + m) :
    ∃ (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal),
      firstIsospectralInput S hn hm a ≫ isospectralToHilbert S hn = familyToFerrers (S := S) hn F ∧
      secondIsospectralInput S hn hm a ≫ isospectralToHilbert S hm = familyToFerrers (S := S) hm G ∧
      isospectralPairUnion S hn hm a h ≫ isospectralToHilbert S h =
        familyToFerrers (S := S) h (F.disjointUnion G hC) := by
  let b := a ≫ isospectralPairDisjointToHilbertOpen S hn hm
  have hb : b ≫ (disjointPairOpen S hn hm).ι ≫ inputPairToBase S hn hm = Spec.algebraMap S K := by
    simpa only [b, Category.assoc, isospectralPairDisjointToHilbertOpen_comp_ι_assoc,
      inputPairToBase, isospectralPairToHilbert_fst_assoc, isospectralPairDisjointOpenToBase,
      isospectralPairToBase, isospectralToBase] using ha
  obtain ⟨F, G, hC, he⟩ := exists_familyPairToDisjointOpen_eq hn hm b hb
  have he' := congrArg (· ≫ (disjointPairOpen S hn hm).ι) he
  have hHil : familyPairToFerrers (S := S) hn hm F G =
      a ≫ (isospectralPairDisjointOpen S hn hm).ι ≫ isospectralPairToHilbert S hn hm := by
    simpa only [b, Category.assoc, familyPairToDisjointOpen_comp,
      isospectralPairDisjointToHilbertOpen_comp_ι] using he'
  refine ⟨F, G, hC, ?_, ?_, ?_⟩
  · simpa only [firstIsospectralInput, Category.assoc, familyPairToFerrers_fst,
      isospectralPairToHilbert_fst] using congrArg (· ≫ pullback.fst _ _) hHil.symm
  · simpa only [secondIsospectralInput, Category.assoc, familyPairToFerrers_snd,
      isospectralPairToHilbert_snd] using congrArg (· ≫ pullback.snd _ _) hHil.symm
  · rw [isospectralPairUnion_toHilbert, isospectralPairUnionHilbertMap, ← Category.assoc]
    change b ≫ globalUnionToFerrers S hn hm h = _
    rw [← he, familyPairToDisjointOpen_comp_globalUnionToFerrers]

private theorem eq_of_isospectralPairUnion_eq_field {K : Type u} [Field K] [IsAlgClosed K]
    (a b : Spec (CommRingCat.of K) ⟶ (isospectralPairDisjointOpen S hn hm : Scheme))
    (h : 0 < n + m)
    (hB : a ≫ isospectralPairDisjointOpenToBase S hn hm = b ≫ isospectralPairDisjointOpenToBase S hn hm)
    (he : isospectralPairUnion S hn hm a h = isospectralPairUnion S hn hm b h) : a = b := by
  let U := isospectralPairDisjointOpen S hn hm
  let pa := a ≫ U.ι ≫ isospectralPairToOrderedPoints S hn hm
  let pb := b ≫ U.ι ≫ isospectralPairToOrderedPoints S hn hm
  have hOrdered : pa = pb := by
    apply (cancel_mono (orderedAppendMap S n m)).mp
    simpa only [pa, pb, U, Category.assoc, isospectralPairUnion_toOrderedPoints,
      isospectralPairUnionOrderedMap] using congrArg (· ≫ isospectralToOrderedPoints S h) he
  let : Algebra S K := ((Spec.preimage (a ≫ isospectralPairDisjointOpenToBase S hn hm)).hom).toAlgebra
  have ha : a ≫ isospectralPairDisjointOpenToBase S hn hm = Spec.algebraMap S K :=
    (Spec.map_preimage _).symm
  have hb : b ≫ isospectralPairDisjointOpenToBase S hn hm = Spec.algebraMap S K := hB.symm.trans ha
  have hpBase : (pa ≫ pullback.fst _ _) ≫ orderedPointToBase S n = Spec.algebraMap S K := by
    calc
      _ = a ≫ U.ι ≫ (isospectralPairToOrderedPoints S hn hm ≫ pullback.fst _ _) ≫
          orderedPointToBase S n := by simp only [pa, Category.assoc]
      _ = a ≫ U.ι ≫ pullback.fst _ _ ≫ (isospectralToOrderedPoints S hn ≫ orderedPointToBase S n) := by
        rw [isospectralPairToOrderedPoints_fst]
        simp only [Category.assoc]
      _ = _ := by
        rw [isospectralToOrderedPoints_comp_toBase]
        exact ha
  have hqBase : (pa ≫ pullback.snd _ _) ≫ orderedPointToBase S m = Spec.algebraMap S K := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (pa ≫ ·) (pullback.condition (f := orderedPointToBase S n)
        (g := orderedPointToBase S m)).symm).trans ((Category.assoc _ _ _).symm.trans hpBase))
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base S _ hpBase
  obtain ⟨q, hq⟩ := exists_orderedPointOf_eq_of_over_base S _ hqBase
  have hpₐ : firstIsospectralInput S hn hm a ≫ isospectralToOrderedPoints S hn = orderedPointOf S p := by
    simpa only [pa, U, firstIsospectralInput, Category.assoc, isospectralPairToOrderedPoints_fst] using hp
  have hqₐ : secondIsospectralInput S hn hm a ≫ isospectralToOrderedPoints S hm = orderedPointOf S q := by
    simpa only [pa, U, secondIsospectralInput, Category.assoc, isospectralPairToOrderedPoints_snd] using hq
  have hpᵦ : firstIsospectralInput S hn hm b ≫ isospectralToOrderedPoints S hn = orderedPointOf S p := by
    rw [hOrdered] at hp
    simpa only [pb, U, firstIsospectralInput, Category.assoc, isospectralPairToOrderedPoints_fst] using hp
  have hqᵦ : secondIsospectralInput S hn hm b ≫ isospectralToOrderedPoints S hm = orderedPointOf S q := by
    rw [hOrdered] at hq
    simpa only [pb, U, secondIsospectralInput, Category.assoc, isospectralPairToOrderedPoints_snd] using hq
  have hPointBase : orderedPointOf S p ≫ orderedPointToBase S n = orderedPointOf S q ≫ orderedPointToBase S m := by
    simp only [orderedPointOf_comp_toBase]
  have hpa : pa = pullback.lift (orderedPointOf S p) (orderedPointOf S q) hPointBase := by
    apply pullback.hom_ext
    · rwa [pullback.lift_fst]
    · rwa [pullback.lift_snd]
  have hAppend : pa ≫ orderedAppendMap S n m = orderedPointOf S (orderedAppend p q) := by
    rw [hpa, pullback_lift_orderedPoints_comp_orderedAppendMap]
  have hSep : ∀ i j, p i ≠ q j := by
    let t : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
    have hs : U.ι (a t) ∈ U := (a t).property
    have hpq := (le_of_eq (isospectralPairDisjointOpen_eq_orderedPreimage S hn hm)) hs
    change (pa ≫ orderedAppendMap S n m) t ∈ orderedBlocksSeparatedOpen S n m at hpq
    rw [hAppend] at hpq
    exact (orderedPointOf_mem_orderedBlocksSeparatedOpen_iff S p q).mp hpq
  obtain ⟨F, G, hC, hF, hG, hUnion⟩ := exists_disjointInputFamilies S hn hm a ha h
  obtain ⟨F', G', hC', hF', hG', hUnion'⟩ := exists_disjointInputFamilies S hn hm b hb h
  have hSameUnion : F'.disjointUnion G' hC' = F.disjointUnion G hC := by
    apply familyToFerrers_injective (S := S) h
    exact hUnion'.symm.trans ((congrArg (· ≫ isospectralToHilbert S h) he.symm).trans hUnion)
  have hLift : HasIsospectralLift S h (familyToFerrers (S := S) h (F.disjointUnion G hC))
      (orderedAppend p q) := by
    refine ⟨isospectralPairUnion S hn hm a h, hUnion, ?_⟩
    rw [isospectralPairUnion_toOrderedPoints]
    simpa only [pa, U, isospectralPairUnionOrderedMap, Category.assoc] using hAppend
  obtain ⟨Q, _, hu⟩ := existsUnique_isospectralBlockFamilies S hn hm (F.disjointUnion G hC) p q hSep hLift
  have h₁ := hu (F, G) ⟨hC, rfl, ⟨firstIsospectralInput S hn hm a, hF, hpₐ⟩,
    ⟨secondIsospectralInput S hn hm a, hG, hqₐ⟩⟩
  have h₂ := hu (F', G') ⟨hC', congrArg AffineFamily.ideal hSameUnion,
    ⟨firstIsospectralInput S hn hm b, hF', hpᵦ⟩, ⟨secondIsospectralInput S hn hm b, hG', hqᵦ⟩⟩
  have hFF : F = F' := congrArg Prod.fst (h₁.trans h₂.symm)
  have hGG : G = G' := congrArg Prod.snd (h₁.trans h₂.symm)
  apply (cancel_mono U.ι).mp
  apply pullback.hom_ext
  · simp only [Category.assoc]
    exact isospectral_hom_ext S hn (hF.trans ((congrArg (familyToFerrers (S := S) hn) hFF).trans hF'.symm))
      (hpₐ.trans hpᵦ.symm)
  · simp only [Category.assoc]
    exact isospectral_hom_ext S hm (hG.trans ((congrArg (familyToFerrers (S := S) hm) hGG).trans hG'.symm))
      (hqₐ.trans hqᵦ.symm)

/-- The ordered disjoint-union morphism cancels on all reduced test schemes. -/
theorem eq_of_isospectralPairUnionToSeparatedOpen_eq {T : Scheme.{u}} [IsReduced T]
    (a b : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) (h : 0 < n + m)
    (he : isospectralPairUnionToSeparatedOpen S hn hm a h =
      isospectralPairUnionToSeparatedOpen S hn hm b h) : a = b := by
  have hBase : a ≫ isospectralPairDisjointOpenToBase S hn hm =
      b ≫ isospectralPairDisjointOpenToBase S hn hm := by
    simpa only [isospectralPairUnionToSeparatedOpen_comp_toBase] using
      congrArg (· ≫ isospectralBlocksSeparatedOpenToBase S h) he
  apply hom_ext_of_geometricResiduePoint (isospectralPairDisjointOpenToBase S hn hm) hBase
  intro x
  let r := geometricResiduePoint T x
  apply eq_of_isospectralPairUnion_eq_field S hn hm (r ≫ a) (r ≫ b) h
  · simpa only [Category.assoc] using congrArg (r ≫ ·) hBase
  · have hx : isospectralPairUnionToSeparatedOpen S hn hm (r ≫ a) h =
        isospectralPairUnionToSeparatedOpen S hn hm (r ≫ b) h := by
      rw [← comp_isospectralPairUnionToSeparatedOpen S hn hm a r h,
        ← comp_isospectralPairUnionToSeparatedOpen S hn hm b r h, he]
    simpa only [isospectralPairUnionToSeparatedOpen_comp_ι] using
      congrArg (· ≫ (isospectralBlocksSeparatedOpen S h).ι) hx

end QtSelection.Geometry.MonomialChart.Atlas
