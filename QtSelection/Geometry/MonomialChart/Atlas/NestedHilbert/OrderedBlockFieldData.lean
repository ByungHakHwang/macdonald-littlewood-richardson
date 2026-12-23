import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedDisjointProduct

/-!
# Underlying field families of disjoint isospectral unions
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

abbrev orderedBlockFirstInput {T : Scheme.{u}}
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) : T ⟶ isospectralHilbertScheme S hn :=
  a ≫ (isospectralPairDisjointOpen S hn hm).ι ≫ pullback.fst _ _

abbrev orderedBlockSecondInput {T : Scheme.{u}}
    (a : T ⟶ (isospectralPairDisjointOpen S hn hm : Scheme)) : T ⟶ isospectralHilbertScheme S hm :=
  a ≫ (isospectralPairDisjointOpen S hn hm).ι ≫ pullback.snd _ _

/-- The actual union at a field point, with its two embedded disjoint families. -/
theorem exists_disjointInputFamilies {K : Type u} [Field K] [Algebra S K]
    (a : Spec (CommRingCat.of K) ⟶ (isospectralPairDisjointOpen S hn hm : Scheme))
    (ha : a ≫ isospectralPairDisjointOpenToBase S hn hm = Spec.algebraMap S K)
    (h : 0 < n + m) :
    ∃ (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal),
      orderedBlockFirstInput S hn hm a ≫ isospectralToHilbert S hn = familyToFerrers (S := S) hn F ∧
      orderedBlockSecondInput S hn hm a ≫ isospectralToHilbert S hm = familyToFerrers (S := S) hm G ∧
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
  · simpa only [orderedBlockFirstInput, Category.assoc, familyPairToFerrers_fst,
      isospectralPairToHilbert_fst] using congrArg (· ≫ pullback.fst _ _) hHil.symm
  · simpa only [orderedBlockSecondInput, Category.assoc, familyPairToFerrers_snd,
      isospectralPairToHilbert_snd] using congrArg (· ≫ pullback.snd _ _) hHil.symm
  · rw [isospectralPairUnion_toHilbert, isospectralPairUnionHilbertMap, ← Category.assoc]
    change b ≫ globalUnionToFerrers S hn hm h = _
    rw [← he, familyPairToDisjointOpen_comp_globalUnionToFerrers]

omit [Algebra ℚ S] in
/-- Recover the family classified by its positive-length Ferrers point. -/
theorem familyOfAffineHilbertPoint_eq_of_ferrers {R : Type u} [CommRing R] [Algebra S R]
    (d : ℕ) (f : Spec (CommRingCat.of R) ⟶ hilbertScheme S (d + 1))
    (F : AffineFamily PlaneVar R (d + 1)) (h : familyToFerrers (S := S) (Nat.succ_pos d) F = f) :
    familyOfAffineHilbertPoint S (d + 1) f = F :=
  familyOfAffineHilbertPoint_eq_of_classifying S (d + 1) f F h

end QtSelection.Geometry.MonomialChart.Atlas
