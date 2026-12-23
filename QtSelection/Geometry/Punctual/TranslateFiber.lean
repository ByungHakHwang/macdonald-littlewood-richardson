import QtSelection.Geometry.Punctual.AffineTranslation
import QtSelection.Geometry.Punctual.OriginChart
import QtSelection.Geometry.AffineFamily.CoordinateChange.Scheme
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedUnion

/-!
# Translation of punctual Hilbert–Chow fibres

Moving the plane coordinates moves a punctual fibre and gives an isomorphism
between the origin fibre and the fibre at any centre over the same base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open Replication

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}

/-- The symmetric product point consisting of `n` copies of a centre. -/
abbrev punctualCentre (n : ℕ) (c : S × S) : Spec (CommRingCat.of S) ⟶ symmetricPointSpace S n :=
  orderedPointOf S (fun _ : OrderedLabel.{u} n ↦ c) ≫ orderedToSymmetricPointSpace S n

/-- The scheme-theoretic Hilbert–Chow fibre at a repeated centre. -/
abbrev punctualHilbertAt (hn : 0 < n) (c : S × S) : Scheme.{u} :=
  pullback (ferrersHilbertChow S hn) (punctualCentre S n c)

omit [Algebra ℚ S] in
@[reassoc]
theorem punctualCentre_over_base (c : S × S) :
    punctualCentre S n c ≫ symmetricPointToBase S n = 𝟙 _ := by
  simp [punctualCentre, ← symmetricCycleMap_comp_toBase, Category.assoc,
    orderedToSymmetricPointSpace_comp_symmetricCycleMap_assoc, orderedCycleMap_comp_toBase]

private theorem affine_punctualCentre_translation {R : Type u} [CommRing R]
    (hn : 0 < n) (c d : S × S)
    (a : Spec (CommRingCat.of R) ⟶ ferrersScheme S hn)
    (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (h : a ≫ ferrersHilbertChow S hn = b ≫ punctualCentre S n c) :
    (a ≫ coordinateChangeFerrers (planeTranslation d) hn) ≫ ferrersHilbertChow S hn =
      b ≫ punctualCentre S n (c.1 + d.1, c.2 + d.2) := by
  let : Algebra S R := (Spec.preimage b).hom.toAlgebra
  have hb : Spec.map (CommRingCat.ofHom (algebraMap S R)) = b := Spec.map_preimage b
  have ha : a ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S R)) := by
    rw [← ferrersHilbertChow_comp_toBase S hn, ← Category.assoc, h, Category.assoc,
      punctualCentre_over_base, Category.comp_id, hb]
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn a ha
  have hBefore : familyToFerrers (S := S) hn F ≫ ferrersHilbertChow S hn =
      orderedPointOf S (fun _ : OrderedLabel.{u} n ↦ (algebraMap S R c.1, algebraMap S R c.2)) ≫
        orderedToSymmetricPointSpace S n := by
    rw [hF, h, ← hb]
    change Spec.map (CommRingCat.ofHom (Algebra.ofId S R).toRingHom) ≫
      (orderedPointOf S (fun _ : OrderedLabel.{u} n ↦ c) ≫ orderedToSymmetricPointSpace S n) = _
    rw [← Category.assoc, orderedPointOf_natural S (Algebra.ofId S R)]
    simp only [Algebra.ofId_apply]
  rw [← hF, coordinateChangeFerrers, affineFamilyTransformFerrersMorphism_apply,
    coordinateChangeNatTrans_apply, extend_planeTranslation]
  rw [← hb]
  change _ = Spec.map (CommRingCat.ofHom (Algebra.ofId S R).toRingHom) ≫
    (orderedPointOf S (fun _ : OrderedLabel.{u} n ↦ (c.1 + d.1, c.2 + d.2)) ≫
      orderedToSymmetricPointSpace S n)
  rw [← Category.assoc, orderedPointOf_natural S (Algebra.ofId S R)]
  simpa only [Algebra.ofId_apply, map_add] using familyToFerrers_hilbertChow_planeTranslation hn F
    (algebraMap S R d.1, algebraMap S R d.2) _ hBefore

/-- A map into a punctual Hilbert–Chow fibre translates to the shifted centre,
on arbitrary scheme bases. -/
theorem punctualCentre_translation {Y : Scheme.{u}} (hn : 0 < n) (c d : S × S)
    (a : Y ⟶ ferrersScheme S hn) (b : Y ⟶ Spec (CommRingCat.of S))
    (h : a ≫ ferrersHilbertChow S hn = b ≫ punctualCentre S n c) :
    (a ≫ coordinateChangeFerrers (planeTranslation d) hn) ≫ ferrersHilbertChow S hn =
      b ≫ punctualCentre S n (c.1 + d.1, c.2 + d.2) := by
  apply schemeHom_ext_of_affine
  intro R j
  have h' : (j ≫ a) ≫ ferrersHilbertChow S hn = (j ≫ b) ≫ punctualCentre S n c := by
    simpa only [Category.assoc] using congrArg (fun x ↦ j ≫ x) h
  simpa only [Category.assoc] using
    affine_punctualCentre_translation S (R := R) hn c d (j ≫ a) (j ≫ b) h'

/-- Translation identifies the actual origin fibre with the actual fibre
at any chosen centre over a rational coefficient algebra. -/
def punctualHilbertTranslateIso (hn : 0 < n) (c : S × S) :
    punctualHilbert S hn ≅ punctualHilbertAt S hn c := by
  let f := ferrersHilbertChow S hn
  let o := punctualCentre S n (0, 0)
  let p := punctualCentre S n c
  let e := planeTranslation c
  have ho : pullback.fst f o ≫ f = pullback.snd f o ≫ o := pullback.condition
  have hp : pullback.fst f p ≫ f = pullback.snd f p ≫ p := pullback.condition
  have ho' := punctualCentre_translation S hn (0, 0) c (pullback.fst f o) (pullback.snd f o) ho
  have hp' := punctualCentre_translation S hn c (-c.1, -c.2) (pullback.fst f p) (pullback.snd f p) hp
  let a : pullback f o ⟶ pullback f p := pullback.lift
    (pullback.fst f o ≫ coordinateChangeFerrers e hn) (pullback.snd f o)
    (by simpa only [f, o, p, e, zero_add, Prod.mk.eta] using ho')
  let b : pullback f p ⟶ pullback f o := pullback.lift
    (pullback.fst f p ≫ coordinateChangeFerrers e.symm hn) (pullback.snd f p)
    (by simpa only [f, o, p, e, planeTranslation_symm, add_neg_cancel] using hp')
  change pullback f o ≅ pullback f p
  refine ⟨a, b, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp only [a, b, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        coordinateChangeFerrers_trans, AlgEquiv.self_trans_symm, coordinateChangeFerrers_refl,
        Category.comp_id, Category.id_comp]
    · simp only [a, b, Category.assoc, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [a, b, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        coordinateChangeFerrers_trans, AlgEquiv.symm_trans_self, coordinateChangeFerrers_refl,
        Category.comp_id, Category.id_comp]
    · simp only [a, b, Category.assoc, pullback.lift_snd, Category.id_comp]

/-- The topological Krull dimension bound for the origin fibre applies at all centres. -/
theorem topologicalKrullDim_punctualHilbertAt_eq_origin (hn : 0 < n) (c : S × S) :
    topologicalKrullDim (punctualHilbertAt S hn c) = topologicalKrullDim (punctualHilbert S hn) := by
  let e := punctualHilbertTranslateIso S hn c
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm

end QtSelection.Geometry.MonomialChart.Atlas
