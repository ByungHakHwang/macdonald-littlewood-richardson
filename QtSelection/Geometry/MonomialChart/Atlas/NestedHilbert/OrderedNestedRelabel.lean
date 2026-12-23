import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedPresentations

/-!
# Relabelling ordered flags while fixing the residual label
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S : Type u) [CommRing S] [Algebra ℚ S]

/-- An isospectral relabelling induces the same permutation on the ordered tuple. -/
@[reassoc]
theorem isospectralRelabelIso_hom_toOrderedPoints {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (isospectralRelabelIso S hn σ).hom ≫ isospectralToOrderedPoints S hn =
      isospectralToOrderedPoints S hn ≫ orderedPointRelabel S σ := by
  simp only [isospectralRelabelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    isospectralHilbertSchemeIso_hom_toPoints, reducedOrderedRelabelIso_hom_toPoints]
  rw [← isospectralHilbertSchemeIso_hom_toPoints_assoc, Iso.inv_hom_id_assoc]

variable (k : ℕ) (σ : Equiv.Perm (OrderedLabel.{u} (k + 2)))

local notation "hL" => Nat.succ_pos (k + 1)
local notation "ρ" => isospectralRelabelIso S hL σ
local notation "a" => isospectralToResidualAmbient S (k + 1)
local notation "b" => nestedHilbertToPlaneResidualAmbient S (k + 1)
local notation "F" => pullback.fst a b
local notation "G" => pullback.snd a b

omit [Algebra ℚ S] in
private theorem orderedPointRelabel_comp_last
    (hσ : σ ⟨Fin.last (k + 1)⟩ = ⟨Fin.last (k + 1)⟩) :
    orderedPointRelabel S σ ≫ orderedLastPointMap S (k + 1) = orderedLastPointMap S (k + 1) := by
  unfold orderedPointRelabel orderedLastPointMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro s
    simp
  · intro v
    simp [hσ]

private theorem isospectralRelabel_comp_ambient
    (hσ : σ ⟨Fin.last (k + 1)⟩ = ⟨Fin.last (k + 1)⟩) : (ρ).hom ≫ a = a := by
  let H := hilbertToBase S (k + 2)
  let P := Spec.algebraMap S (MvPolynomial QuadraticChart.PlaneVar S)
  let o := isospectralToOrderedPoints S hL
  let l := orderedLastPointMap S (k + 1)
  have hF : a ≫ pullback.fst H P = isospectralToHilbert S hL :=
    isospectralToResidualAmbient_fst S (k + 1)
  have hG : a ≫ pullback.snd H P = o ≫ l :=
    isospectralToResidualAmbient_snd S (k + 1)
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg ((ρ).hom ≫ ·) hF).trans
        ((isospectralRelabelIso_hom_toHilbert S hL σ).trans hF.symm))
  · calc
      _ = (ρ).hom ≫ o ≫ l := (Category.assoc _ _ _).trans (congrArg ((ρ).hom ≫ ·) hG)
      _ = ((ρ).hom ≫ o) ≫ l := (Category.assoc _ _ _).symm
      _ = (o ≫ orderedPointRelabel S σ) ≫ l :=
        congrArg (· ≫ l) (isospectralRelabelIso_hom_toOrderedPoints S hL σ)
      _ = o ≫ l := (Category.assoc _ _ _).trans
        (congrArg (o ≫ ·) (orderedPointRelabel_comp_last S k σ hσ))
      _ = _ := hG.symm

private def orderedNestedResidualRawRelabel (e : isospectralHilbertScheme S hL ≅
    isospectralHilbertScheme S hL) (he : e.hom ≫ a = a) :
    orderedNestedResidualRaw S (k + 1) ≅ orderedNestedResidualRaw S (k + 1) where
  hom := pullback.lift (F ≫ e.hom) G (by rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (F ≫ e.inv) G (by
    have hei : e.inv ≫ a = a := by
      calc
        _ = e.inv ≫ e.hom ≫ a := congrArg (e.inv ≫ ·) he.symm
        _ = _ := Iso.inv_hom_id_assoc e a
    rw [Category.assoc, hei, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]

private theorem orderedNestedResidualRawRelabel_toLarge
    (e : isospectralHilbertScheme S hL ≅ isospectralHilbertScheme S hL) (he : e.hom ≫ a = a) :
    (schemeReductionIso (orderedNestedResidualRawRelabel S k e he)).hom ≫
      orderedNestedResidualProjection S (k + 1) =
      orderedNestedResidualProjection S (k + 1) ≫ e.hom := by
  simp only [schemeReductionIso, Category.assoc, schemeReductionMap_comp_assoc,
    orderedNestedResidualRawRelabel, pullback.lift_fst]

/-- A permutation fixing the final label acts on the full ordered nested scheme. -/
def orderedNestedRelabelIso (hσ : σ ⟨Fin.last (k + 1)⟩ = ⟨Fin.last (k + 1)⟩) :
    orderedNestedFirstScheme S k ≅ orderedNestedFirstScheme S k :=
  orderedNestedPresentationsIso S k ≪≫
    schemeReductionIso (orderedNestedResidualRawRelabel S k ρ
      (isospectralRelabel_comp_ambient S k σ hσ)) ≪≫
    (orderedNestedPresentationsIso S k).symm

theorem orderedNestedRelabelIso_hom_toLarge (hσ : σ ⟨Fin.last (k + 1)⟩ = ⟨Fin.last (k + 1)⟩) :
    (orderedNestedRelabelIso S k σ hσ).hom ≫ orderedNestedFirstToLarge S k =
      orderedNestedFirstToLarge S k ≫ (ρ).hom := by
  let J := orderedNestedPresentationsIso S k
  let g := orderedNestedResidualProjection S (k + 1)
  have hJ : J.hom ≫ g = orderedNestedFirstToLarge S k :=
    orderedNestedPresentationsIso_hom_toLarge S k
  let e := schemeReductionIso (orderedNestedResidualRawRelabel S k ρ
    (isospectralRelabel_comp_ambient S k σ hσ))
  change (J.hom ≫ e.hom ≫ J.inv) ≫ orderedNestedFirstToLarge S k =
    orderedNestedFirstToLarge S k ≫ (ρ).hom
  have he : e.hom ≫ g = g ≫ (ρ).hom :=
    orderedNestedResidualRawRelabel_toLarge S k ρ (isospectralRelabel_comp_ambient S k σ hσ)
  calc
    _ = ((J.hom ≫ e.hom) ≫ J.inv) ≫ orderedNestedFirstToLarge S k :=
      congrArg (· ≫ orderedNestedFirstToLarge S k) (Category.assoc J.hom e.hom J.inv).symm
    _ = (J.hom ≫ e.hom) ≫ J.inv ≫ J.hom ≫ g :=
      (Category.assoc _ _ _).trans (congrArg ((J.hom ≫ e.hom) ≫ J.inv ≫ ·) hJ.symm)
    _ = (J.hom ≫ e.hom) ≫ g := congrArg ((J.hom ≫ e.hom) ≫ ·) (J.inv_hom_id_assoc g)
    _ = J.hom ≫ g ≫ (ρ).hom :=
      (Category.assoc _ _ _).trans (congrArg (J.hom ≫ ·) he)
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ρ).hom) hJ)

end QtSelection.Geometry.MonomialChart.Atlas
