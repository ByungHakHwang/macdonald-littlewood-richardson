import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.DisjointField
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SchemeForward
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedOpen
import QtSelection.Geometry.Replication.AffineDisjointOpen

/-!
# Identifying the two disjoint opens on the isospectral product

The open where the Hilbert families are disjoint is exactly the inverse
image of the open of cross-block separated ordered labels.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}

/-- The Hilbert-disjoint open is the open defined by separation of the two
blocks of ordered labels. The equality is an equality of opens of the
actual relative product of the isospectral schemes. -/
theorem isospectralPairDisjointOpen_eq_orderedPreimage (hn : 0 < n) (hm : 0 < m) :
    isospectralPairDisjointOpen S hn hm =
      (isospectralPairToOrderedPoints S hn hm ≫ orderedAppendMap S n m) ⁻¹ᵁ
        orderedBlocksSeparatedOpen S n m := by
  ext x
  let Y := isospectralPair S hn hm
  let Kx := Y.residueField x
  let K := AlgebraicClosure Kx
  let ρ : Spec (CommRingCat.of K) ⟶ Spec Kx :=
    Spec.map (CommRingCat.ofHom (algebraMap Kx K))
  let z : Spec (CommRingCat.of K) ⟶ Y := ρ ≫ Y.fromSpecResidueField x
  let t : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have ht : z t = x := by
    unfold z
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  let z₁ := z ≫ pullback.fst (isospectralToBase S hn) (isospectralToBase S hm)
  let z₂ := z ≫ pullback.snd (isospectralToBase S hn) (isospectralToBase S hm)
  let : Algebra S K := ((Spec.preimage (z₁ ≫ isospectralToBase S hn)).hom).toAlgebra
  let b := Spec.map (CommRingCat.ofHom (algebraMap S K))
  have hz₁ : z₁ ≫ isospectralToBase S hn = b := (Spec.map_preimage _).symm
  have hz₂ : z₂ ≫ isospectralToBase S hm = b := by
    rw [← hz₁]
    let f := isospectralToBase S hn
    let g := isospectralToBase S hm
    change (z ≫ pullback.snd f g) ≫ g = (z ≫ pullback.fst f g) ≫ f
    exact (Category.assoc z (pullback.snd f g) g).trans
      ((congrArg (z ≫ ·) (pullback.condition (f := f) (g := g)).symm).trans
        (Category.assoc z (pullback.fst f g) f).symm)
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq (S := S) hn (z₁ ≫ isospectralToHilbert S hn)
    (by simpa only [Category.assoc] using hz₁)
  obtain ⟨G, hG⟩ := exists_familyToFerrers_eq (S := S) hm (z₂ ≫ isospectralToHilbert S hm)
    (by simpa only [Category.assoc] using hz₂)
  have orderedOverBase {l : ℕ} (hl : 0 < l) (w : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S hl)
      (hw : w ≫ isospectralToBase S hl = b) :
      (w ≫ isospectralToOrderedPoints S hl) ≫ orderedPointToBase S l = b :=
    (Category.assoc _ _ _).trans
      ((congrArg (w ≫ ·) (isospectralToOrderedPoints_comp_toBase S hl)).trans hw)
  obtain ⟨p, hp⟩ := exists_orderedPointOf_eq_of_over_base S _ (orderedOverBase hn z₁ hz₁)
  obtain ⟨q, hq⟩ := exists_orderedPointOf_eq_of_over_base S _ (orderedOverBase hm z₂ hz₂)
  have hFamilyPair : z ≫ isospectralPairToHilbert S hn hm = familyPairToFerrers (S := S) hn hm F G := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, isospectralPairToHilbert_fst, familyPairToFerrers_fst, z₁] using hF.symm
    · simpa only [Category.assoc, isospectralPairToHilbert_snd, familyPairToFerrers_snd, z₂] using hG.symm
  have hBase : orderedPointOf S p ≫ orderedPointToBase S n = orderedPointOf S q ≫ orderedPointToBase S m := by
    rw [orderedPointOf_comp_toBase, orderedPointOf_comp_toBase]
  have hOrderPair : z ≫ isospectralPairToOrderedPoints S hn hm =
      pullback.lift (orderedPointOf S p) (orderedPointOf S q) hBase := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, isospectralPairToOrderedPoints_fst, pullback.lift_fst, z₁] using hp
    · simpa only [Category.assoc, isospectralPairToOrderedPoints_snd, pullback.lift_snd, z₂] using hq
  have hList : z ≫ isospectralPairToOrderedPoints S hn hm ≫ orderedAppendMap S n m =
      orderedPointOf S (orderedAppend p q) := by
    rw [← Category.assoc, hOrderPair, pullback_lift_orderedPoints_comp_orderedAppendMap]
  change isospectralPairToHilbert S hn hm x ∈ disjointPairOpen S hn hm ↔
    (isospectralPairToOrderedPoints S hn hm ≫ orderedAppendMap S n m) x ∈
      orderedBlocksSeparatedOpen S n m
  rw [← ht]
  change (z ≫ isospectralPairToHilbert S hn hm) t ∈ disjointPairOpen S hn hm ↔
    (z ≫ isospectralPairToOrderedPoints S hn hm ≫ orderedAppendMap S n m) t ∈
      orderedBlocksSeparatedOpen S n m
  rw [hFamilyPair, hList, orderedPointOf_mem_orderedBlocksSeparatedOpen_iff]
  change t ∈ familyPairToFerrers (S := S) hn hm F G ⁻¹ᵁ disjointPairOpen S hn hm ↔ _
  rw [familyPairToFerrers_preimage_disjointPairOpen]
  change t ∈ F.disjointLocus G ↔ _
  rw [← isCoprime_iff_crossSeparated_of_isospectralPoints hn hm F G p q z₁ z₂ hF.symm hG.symm hp hq,
    AffineFamily.isCoprime_iff_forall_mem_disjointLocus]
  exact ⟨fun ht i ↦ Subsingleton.elim (t : PrimeSpectrum K) i ▸ ht, fun h ↦ h t⟩

end QtSelection.Geometry.MonomialChart.Atlas
