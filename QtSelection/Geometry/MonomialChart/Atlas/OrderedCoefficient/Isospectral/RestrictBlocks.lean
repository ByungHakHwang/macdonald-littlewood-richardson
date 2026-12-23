import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedForward

/-!
# Restricting the isospectral block decomposition to an ordered open

An isomorphism over the maximal separated open restricts to the two
preimages of every smaller open, retaining its maps to the ambient schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

private theorem preimage_eq_of_iso_over {X Y Z : Scheme.{u}} {W : X.Opens} {U : Y.Opens}
    {f : X ⟶ Z} {g : Y ⟶ Z} {e : (W : Scheme) ≅ (U : Scheme)}
    (he : e.hom ≫ U.ι ≫ g = W.ι ≫ f) (V : Z.Opens) :
    W.ι ⁻¹ᵁ (f ⁻¹ᵁ V) = e.hom ⁻¹ᵁ (U.ι ⁻¹ᵁ (g ⁻¹ᵁ V)) := by
  simpa only [Scheme.Hom.comp_preimage] using (congrArg (fun k ↦ k ⁻¹ᵁ V) he).symm

private def restrictIsoOver {X Y Z : Scheme.{u}} {W : X.Opens} {U : Y.Opens}
    {f : X ⟶ Z} {g : Y ⟶ Z} (e : (W : Scheme) ≅ (U : Scheme))
    (he : e.hom ≫ U.ι ≫ g = W.ι ≫ f) (V : Z.Opens)
    (hW : f ⁻¹ᵁ V ≤ W) (hU : g ⁻¹ᵁ V ≤ U) :
    (f ⁻¹ᵁ V : Scheme) ≅ (g ⁻¹ᵁ V : Scheme) :=
  (Scheme.Opens.isoOfLE hW).symm ≪≫ (W : Scheme).isoOfEq (preimage_eq_of_iso_over he V) ≪≫
    e.hom.preimageIso (U.ι ⁻¹ᵁ (g ⁻¹ᵁ V)) ≪≫ Scheme.Opens.isoOfLE hU

private theorem restrictIsoOver_hom_ι {X Y Z : Scheme.{u}} {W : X.Opens} {U : Y.Opens}
    {f : X ⟶ Z} {g : Y ⟶ Z} (e : (W : Scheme) ≅ (U : Scheme))
    (he : e.hom ≫ U.ι ≫ g = W.ι ≫ f) (V : Z.Opens)
    (hW : f ⁻¹ᵁ V ≤ W) (hU : g ⁻¹ᵁ V ≤ U) :
    (restrictIsoOver e he V hW hU).hom ≫ (g ⁻¹ᵁ V).ι = X.homOfLE hW ≫ e.hom ≫ U.ι := by
  have hIncl : (Scheme.Opens.isoOfLE hW).inv ≫ (W.ι ⁻¹ᵁ (f ⁻¹ᵁ V)).ι = X.homOfLE hW := by
    apply (cancel_mono W.ι).mp
    simp [Category.assoc]
  simp [restrictIsoOver, Category.assoc, reassoc_of% hIncl]

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The projection of the isospectral pair to the ordered space of total length. -/
abbrev isospectralPairAppendedPoints : isospectralPair S hn hm ⟶ orderedPointSpace S (n + m) :=
  isospectralPairToOrderedPoints S hn hm ≫ orderedAppendMap S n m

/-- Any separated ordered open pulls back inside the disjoint isospectral pair locus. -/
theorem preimage_le_isospectralPairDisjointOpen (V : (orderedPointSpace S (n + m)).Opens)
    (hV : V ≤ orderedBlocksSeparatedOpen S n m) :
    isospectralPairAppendedPoints S hn hm ⁻¹ᵁ V ≤ isospectralPairDisjointOpen S hn hm := by
  rw [isospectralPairDisjointOpen_eq_orderedPreimage]
  exact (isospectralPairAppendedPoints S hn hm).preimage_mono hV

variable (e : (isospectralPairDisjointOpen S hn hm : Scheme) ≅
  (isospectralBlocksSeparatedOpen S h : Scheme))
variable (he : e.hom ≫ (isospectralBlocksSeparatedOpen S h).ι ≫ isospectralToOrderedPoints S h =
  (isospectralPairDisjointOpen S hn hm).ι ≫ isospectralPairAppendedPoints S hn hm)
variable (V : (orderedPointSpace S (n + m)).Opens) (hV : V ≤ orderedBlocksSeparatedOpen S n m)

/-- The isospectral decomposition on an arbitrary cross-block separated open. -/
def isospectralRestrictBlocks :
    (isospectralPairAppendedPoints S hn hm ⁻¹ᵁ V : Scheme) ≅
      (isospectralToOrderedPoints S h ⁻¹ᵁ V : Scheme) :=
  restrictIsoOver e he V (preimage_le_isospectralPairDisjointOpen S hn hm V hV)
    ((isospectralToOrderedPoints S h).preimage_mono hV)

/-- The restricted map agrees with the maximal-open isomorphism in the ambient isospectral scheme. -/
@[reassoc]
theorem isospectralRestrictBlocks_hom_ι :
    (isospectralRestrictBlocks S hn hm h e he V hV).hom ≫ (isospectralToOrderedPoints S h ⁻¹ᵁ V).ι =
      (isospectralPair S hn hm).homOfLE (preimage_le_isospectralPairDisjointOpen S hn hm V hV) ≫
        e.hom ≫ (isospectralBlocksSeparatedOpen S h).ι :=
  restrictIsoOver_hom_ι e he V _ _

/-- The arbitrary-open decomposition is an isomorphism over the ordered point space. -/
@[reassoc (attr := simp)]
theorem isospectralRestrictBlocks_hom_toOrderedPoints :
    (isospectralRestrictBlocks S hn hm h e he V hV).hom ≫
      (isospectralToOrderedPoints S h ⁻¹ᵁ V).ι ≫ isospectralToOrderedPoints S h =
    (isospectralPairAppendedPoints S hn hm ⁻¹ᵁ V).ι ≫ isospectralPairAppendedPoints S hn hm := by
  rw [isospectralRestrictBlocks_hom_ι_assoc]
  exact (congrArg ((isospectralPair S hn hm).homOfLE
    (preimage_le_isospectralPairDisjointOpen S hn hm V hV) ≫ ·) he).trans
      ((isospectralPair S hn hm).homOfLE_ι_assoc _ _)

/-- The restricted isomorphism retains the Hilbert disjoint-union map. -/
@[reassoc]
theorem isospectralRestrictBlocks_hom_toHilbert
    (heH : e.hom ≫ (isospectralBlocksSeparatedOpen S h).ι ≫ isospectralToHilbert S h =
      isospectralPairUnionHilbertMap S hn hm h) :
    (isospectralRestrictBlocks S hn hm h e he V hV).hom ≫
      (isospectralToOrderedPoints S h ⁻¹ᵁ V).ι ≫ isospectralToHilbert S h =
      (isospectralPair S hn hm).homOfLE (preimage_le_isospectralPairDisjointOpen S hn hm V hV) ≫
        isospectralPairUnionHilbertMap S hn hm h := by
  rw [isospectralRestrictBlocks_hom_ι_assoc]
  exact congrArg ((isospectralPair S hn hm).homOfLE
    (preimage_le_isospectralPairDisjointOpen S hn hm V hV) ≫ ·) heH

end QtSelection.Geometry.MonomialChart.Atlas
