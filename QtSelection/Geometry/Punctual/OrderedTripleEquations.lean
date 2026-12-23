import QtSelection.Geometry.Punctual.PolynomialEqualizer
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTriple

/-!
# The exact affine equations of the ordered triple
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Punctual

universe u

private def pullbackEqualizerIso {T X Y : Scheme.{u}} (f g : X ⟶ Y) (a : T ⟶ X) :
    pullback a (equalizer.ι f g) ≅ equalizer (a ≫ f) (a ≫ g) where
  hom := equalizer.lift (pullback.fst _ _) (by
    simp only [← Category.assoc]
    rw [pullback.condition]
    simpa only [Category.assoc] using congrArg
      (fun m ↦ pullback.snd a (equalizer.ι f g) ≫ m) (equalizer.condition f g))
  inv := pullback.lift (equalizer.ι _ _)
    (equalizer.lift (equalizer.ι _ _ ≫ a) (by
      simpa only [Category.assoc] using equalizer.condition (a ≫ f) (a ≫ g))) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · apply equalizer.hom_ext
      simp only [Category.assoc, pullback.lift_snd_assoc, equalizer.lift_ι, Category.id_comp,
        equalizer.lift_ι_assoc]
      exact pullback.condition
  inv_hom_id := by
    apply equalizer.hom_ext
    simp

@[reassoc (attr := simp)]
private theorem pullbackEqualizerIso_inv_fst {T X Y : Scheme.{u}} (f g : X ⟶ Y) (a : T ⟶ X) :
    (pullbackEqualizerIso f g a).inv ≫ pullback.fst _ _ = equalizer.ι _ _ := by
  simp [pullbackEqualizerIso]

private def equalizerIsoOfHomEq {X Y : Scheme.{u}} {a b a' b' : X ⟶ Y}
    (ha : a = a') (hb : b = b') : equalizer a b ≅ equalizer a' b' := by
  subst a'
  subst b'
  exact Iso.refl _

@[reassoc (attr := simp)]
private theorem equalizerIsoOfHomEq_inv_ι {X Y : Scheme.{u}} {a b a' b' : X ⟶ Y}
    (ha : a = a') (hb : b = b') :
    (equalizerIsoOfHomEq ha hb).inv ≫ equalizer.ι a b = equalizer.ι a' b' := by
  subst a'
  subst b'
  simp [equalizerIsoOfHomEq]

private theorem pullbackEqualizerIso_chain_inv_fst {T X Y W : Scheme.{u}} (f g : X ⟶ Y) (a : T ⟶ X)
    {f' g' : T ⟶ Y} (hf : a ≫ f = f') (hg : a ≫ g = g') (e : equalizer f' g' ≅ W) :
    (pullbackEqualizerIso f g a ≪≫ equalizerIsoOfHomEq hf hg ≪≫ e).inv ≫ pullback.fst _ _ =
      e.inv ≫ equalizer.ι f' g' := by
  simp only [Iso.trans_inv, Category.assoc, pullbackEqualizerIso_inv_fst, equalizerIsoOfHomEq_inv_ι]

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "pairBase" => pullback.fst (isospectralToBase S hn) (isospectralToBase S hm) ≫
  isospectralToBase S hn
local notation "leftLabels" => pullback.fst pairBase (isospectralToBase S h) ≫
  isospectralPairAppend S hn hm
local notation "rightLabels" => pullback.snd pairBase (isospectralToBase S h) ≫
  isospectralToOrderedPoints S h

private theorem tripleLabels_over_base :
    leftLabels ≫ orderedPointToBase S (n + m) = rightLabels ≫ orderedPointToBase S (n + m) := by
  calc
    _ = pullback.fst pairBase (isospectralToBase S h) ≫ pairBase := by
      rw [Category.assoc, isospectralPairAppend_over_base]
    _ = pullback.snd pairBase (isospectralToBase S h) ≫ isospectralToBase S h :=
      pullback.condition (f := pairBase) (g := isospectralToBase S h)
    _ = _ := by rw [Category.assoc, isospectralToOrderedPoints_comp_toBase]

variable {A : Type u} [CommRing A] (c : Spec (CommRingCat.of A) ⟶ isospectralTriple S hn hm h)

local notation "f" => CommRingCat.Hom.hom (Spec.preimage (c ≫ leftLabels))
local notation "g" => CommRingCat.Hom.hom (Spec.preimage (c ≫ rightLabels))

private theorem tripleChartLabelCoefficients_eq : (f).comp C = (g).comp C := by
  have hBase : (c ≫ leftLabels) ≫ orderedPointToBase S (n + m) =
      (c ≫ rightLabels) ≫ orderedPointToBase S (n + m) := by
    simp only [Category.assoc, tripleLabels_over_base S hn hm h]
  rw [orderedPointToBase, ← Spec.map_preimage (c ≫ leftLabels),
    ← Spec.map_preimage (c ≫ rightLabels), ← Spec.map_comp, ← Spec.map_comp] at hBase
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hBase)

private theorem tripleChartLeftSpecMap : Spec.map (CommRingCat.ofHom (f)) = c ≫ leftLabels :=
  Spec.map_preimage (c ≫ leftLabels)

private theorem tripleChartRightSpecMap : Spec.map (CommRingCat.ofHom (g)) = c ≫ rightLabels :=
  Spec.map_preimage (c ≫ rightLabels)

/-- The equations matching the two ordered coordinate lists on the chart. -/
def orderedUnionTripleChartIdeal : Ideal A := polynomialDifferenceIdeal (f) (g)

omit [Algebra ℚ S] in
/-- There are two available plane-coordinate equations per ordered label. -/
def orderedLabelCoordinateEquivFin (r : ℕ) :
    (OrderedLabel.{u} r × Bool) ≃ Fin (2 * r) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

/-- The ordered matching equations indexed by `Fin (2 * (n + m))`. -/
def orderedUnionTripleChartEquation (i : Fin (2 * (n + m))) : A :=
  let j := (orderedLabelCoordinateEquivFin (n + m)).symm i
  (f) (X j) - (g) (X j)

/-- The `2 * (n + m)` coordinate differences generate the matching ideal. -/
theorem orderedUnionTripleChartIdeal_eq_span_equations :
    orderedUnionTripleChartIdeal S hn hm h c =
      Ideal.span (Set.range (orderedUnionTripleChartEquation S hn hm h c)) := by
  unfold orderedUnionTripleChartIdeal polynomialDifferenceIdeal orderedUnionTripleChartEquation
  congr 1
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨orderedLabelCoordinateEquivFin (n + m) i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(orderedLabelCoordinateEquivFin (n + m)).symm i, rfl⟩

/-- On any affine chart, the actual ordered triple is the spectrum of the
coordinate-difference quotient. -/
def orderedUnionTripleChartSpecIso :
    pullback c (orderedUnionTripleInclusion S hn hm h) ≅
      Spec (CommRingCat.of (A ⧸ orderedUnionTripleChartIdeal S hn hm h c)) :=
  pullbackEqualizerIso leftLabels rightLabels c ≪≫
    equalizerIsoOfHomEq (tripleChartLeftSpecMap S hn hm h c).symm
      (tripleChartRightSpecMap S hn hm h c).symm ≪≫
    polynomialEqualizerSpecIso (f) (g) (tripleChartLabelCoefficients_eq S hn hm h c)

/-- The affine inclusion is the opposite of the displayed quotient map. -/
theorem orderedUnionTripleChartSpecIso_inv_fst :
    (orderedUnionTripleChartSpecIso S hn hm h c).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (orderedUnionTripleChartIdeal S hn hm h c))) := by
  exact (pullbackEqualizerIso_chain_inv_fst leftLabels rightLabels c
    (tripleChartLeftSpecMap S hn hm h c).symm (tripleChartRightSpecMap S hn hm h c).symm
    (polynomialEqualizerSpecIso (f) (g) (tripleChartLabelCoefficients_eq S hn hm h c))).trans
    (polynomialEqualizerSpecIso_inv_ι (f) (g) (tripleChartLabelCoefficients_eq S hn hm h c))

end QtSelection.Geometry.MonomialChart.Atlas
