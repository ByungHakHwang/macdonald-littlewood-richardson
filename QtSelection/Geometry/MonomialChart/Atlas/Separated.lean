import Mathlib.AlgebraicGeometry.Morphisms.Separated
import QtSelection.Geometry.MonomialChart.Atlas.Ferrers
import QtSelection.Geometry.MonomialChart.Atlas.OverlapClosed

/-!
# Separatedness of the monomial chart atlas

The affine chart cover identifies each restriction of the relative diagonal
with the overlap morphism into the product of the two charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {J : Type u} (words : J → ι → ℕ × ℕ)
variable (hasOne : ∀ j, ∃ i, words j i = (0, 0))

/-- The monomial chart atlas is separated over its coefficient ring. -/
theorem gluedToBase_isSeparated : IsSeparated (gluedToBase S words hasOne) := by
  let D := glueData S words hasOne
  let f := gluedToBase S words hasOne
  let Q : AffineTargetMorphismProperty := fun X _ g ↦
    IsAffine X ∧ Function.Surjective g.appTop
  let : HasAffineProperty @IsClosedImmersion Q := IsClosedImmersion.hasAffineProperty
  let : Q.IsLocal := HasAffineProperty.isLocal_affineProperty @IsClosedImmersion
  apply (isSeparated_iff f).2
  change MorphismProperty.diagonal (@IsClosedImmersion : MorphismProperty Scheme.{u}) f
  apply (HasAffineProperty.diagonal_iff @IsClosedImmersion (Q := Q) (f := f)).mp
  have hAffine (j : D.openCover.I₀) : IsAffine (D.openCover.X j) := by
    change IsAffine (chart S (words j))
    infer_instance
  refine AffineTargetMorphismProperty.diagonal_of_openCover_source f D.openCover fun j k ↦ ?_
  change J at j k
  let u (l : J) := chartInGlued S words hasOne l
  let e : overlap S (words j) (words k) ≅ pullback (u j) (u k) :=
    (D.vPullbackConeIsLimit j k).conePointUniqueUpToIso (pullback.isLimit (D.ι j) (D.ι k))
  let c : pullback (u j ≫ f) (u k ≫ f) ≅
      pullback (chartToBase S (words j)) (chartToBase S (words k)) :=
    pullback.congrHom (chartInGlued_comp_gluedToBase S words hasOne j)
      (chartInGlued_comp_gluedToBase S words hasOne k)
  let m := pullback.mapDesc (u j) (u k) f
  have hm : e.hom ≫ m ≫ c.hom = overlapPair S (words j) (words k) := by
    unfold overlapPair
    apply pullback.hom_ext
    · have hc : c.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
        dsimp only [c]
        rw [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
      have hm' : m ≫ pullback.fst _ _ = pullback.fst _ _ := by
        dsimp only [m]
        rw [pullback.lift_fst, Category.comp_id]
      rw [Category.assoc, Category.assoc, hc, hm', pullback.lift_fst]
      exact IsLimit.conePointUniqueUpToIso_hom_comp (D.vPullbackConeIsLimit j k)
        (pullback.isLimit (D.ι j) (D.ι k)) WalkingCospan.left
    · have hc : c.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
        dsimp only [c]
        rw [pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
      have hm' : m ≫ pullback.snd _ _ = pullback.snd _ _ := by
        dsimp only [m]
        rw [pullback.lift_snd, Category.comp_id]
      rw [Category.assoc, Category.assoc, hc, hm', pullback.lift_snd]
      exact IsLimit.conePointUniqueUpToIso_hom_comp (D.vPullbackConeIsLimit j k)
        (pullback.isLimit (D.ι j) (D.ι k)) WalkingCospan.right
  have hTarget : IsAffine (pullback (u j ≫ f) (u k ≫ f)) := by
    change IsAffine (pullback (chartInGlued S words hasOne j ≫ gluedToBase S words hasOne)
      (chartInGlued S words hasOne k ≫ gluedToBase S words hasOne))
    infer_instance
  change Q m
  apply (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)).mp
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom,
    ← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ c.hom,
    Category.assoc, hm]
  exact overlapPair_isClosedImmersion S (words j) (words k)

/-- The Ferrers atlas of positive colength is separated over its coefficient ring. -/
instance ferrersToBase_isSeparated {n : ℕ} (hn : 0 < n) :
    IsSeparated (ferrersToBase S hn) :=
  gluedToBase_isSeparated S ferrersWords (ferrersWords_hasOne hn)

end QtSelection.Geometry.MonomialChart.Atlas
