import QtSelection.Geometry.Character.GraphClosureEmptyNativeTorus
import QtSelection.Geometry.Character.OrderedChartScaleOverBase

/-!
# Coordinate scaling on the native affine empty-input matching
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] {n : ℕ} (R : Type u) [CommRing R]
  (hn : 0 < n) (a b : Kˣ) (σ : R →+* R)

local notation "Sσ" => Spec.map (CommRingCat.ofHom σ)
local notation "p" => isospectralToHilbert K hn
local notation "o" => isospectralToOrderedPoints K hn
local notation "f" => ferrersToBase K hn
local notation "H" => ferrersCoordinateTorus K hn a b
local notation "O" => isospectralCoordinateTorus K hn a b
local notation "P" => orderedPointCoordinateTorus K (n := n) a b

section Fiber

set_option quotPrecheck false
set_option hygiene false
local notation "C" => CoordinateRing K (ferrersWords F)
local notation "A" => orderedChartFiberRing K F R
local notation "c" => ferrersChartInclusion K hn F
local notation "g" => Spec.algebraMap C R ≫ c
local notation "i" => emptyInputOrderedFiberChart K R hn F
set_option hygiene true

variable (F : FerrersIndex.{u} n) [Algebra (CoordinateRing K (ferrersWords F)) R]

private theorem singleHilbertChart_coordinateTorus
    (h : σ.comp (algebraMap C R) =
      (algebraMap C R).comp (chartScale K (ferrersWords F) a b).toRingHom) :
    (Sσ) ≫ (g) = (g) ≫ (H) := by
  let j := Spec.algebraMap C R
  let t := Spec.map (CommRingCat.ofHom (chartScale K (ferrersWords F) a b).toRingHom)
  have hj : (Sσ) ≫ j = j ≫ t := by
    simp only [j, t, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r)) h
  calc
    _ = ((Sσ) ≫ j) ≫ (c) := (Category.assoc _ _ _).symm
    _ = (j ≫ t) ≫ (c) := congrArg (· ≫ (c)) hj
    _ = j ≫ (t ≫ (c)) := Category.assoc _ _ _
    _ = j ≫ ((c) ≫ (H)) := congrArg (j ≫ ·) (ferrersChartInclusion_coordinateTorus K hn a b F)
    _ = _ := (Category.assoc _ _ _).symm

variable [Algebra ℚ K]

local notation "u" => Spec.algebraMap R A

/-- The coordinate torus on a single affine ordered fiber is its explicit semilinear ring map. -/
@[reassoc]
theorem emptyInputOrderedFiberChart_coordinateTorus
    (h : σ.comp (algebraMap C R) =
      (algebraMap C R).comp (chartScale K (ferrersWords F) a b).toRingHom) :
    Spec.map (CommRingCat.ofHom (orderedChartFiberScaleOver K F R a b σ h)) ≫ (i) = (i) ≫ (O) := by
  let SA := Spec.map (CommRingCat.ofHom (orderedChartFiberScaleOver K F R a b σ h))
  apply isospectral_hom_ext K hn
  · have hw : (u) ≫ (g) = (i) ≫ (p) := (emptyInputOrderedFiberChart_isPullback K R hn F).w
    have hu : (SA) ≫ (u) = (u) ≫ (Sσ) := by
      simp only [SA, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r))
        (RingHom.ext (orderedChartFiberScaleOver_algebraMap K F R a b σ h))
    calc
      ((SA) ≫ (i)) ≫ (p) = (SA) ≫ ((i) ≫ (p)) := Category.assoc _ _ _
      _ = (SA) ≫ ((u) ≫ (g)) := congrArg ((SA) ≫ ·) hw.symm
      _ = ((SA) ≫ (u)) ≫ (g) := (Category.assoc _ _ _).symm
      _ = ((u) ≫ (Sσ)) ≫ (g) := congrArg (· ≫ (g)) hu
      _ = (u) ≫ ((Sσ) ≫ (g)) := Category.assoc _ _ _
      _ = (u) ≫ ((g) ≫ (H)) := congrArg ((u) ≫ ·) (singleHilbertChart_coordinateTorus K R hn a b σ F h)
      _ = ((u) ≫ (g)) ≫ (H) := (Category.assoc _ _ _).symm
      _ = ((i) ≫ (p)) ≫ (H) := congrArg (· ≫ (H)) hw
      _ = (i) ≫ ((p) ≫ (H)) := Category.assoc _ _ _
      _ = (i) ≫ ((O) ≫ (p)) := congrArg ((i) ≫ ·) (isospectralCoordinateTorus_toHilbert K hn a b).symm
      _ = ((i) ≫ (O)) ≫ (p) := (Category.assoc _ _ _).symm
  · let j := Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K F R))
    have hj : (i) ≫ (o) = j := by
      simpa only [emptyInputOrderedFiberChart, Category.assoc] using
        isospectralChartFiberCoordinateIso_inv_toOrderedPoints K F R hn
    have hjo : (SA) ≫ j = j ≫ (P) := by
      simp only [SA, j, orderedPointCoordinateTorus, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r))
        (RingHom.ext (orderedChartFiberScaleOver_projection K F R a b σ h))
    calc
      ((SA) ≫ (i)) ≫ (o) = (SA) ≫ ((i) ≫ (o)) := Category.assoc _ _ _
      _ = (SA) ≫ j := congrArg ((SA) ≫ ·) hj
      _ = j ≫ (P) := hjo
      _ = ((i) ≫ (o)) ≫ (P) := congrArg (· ≫ (P)) hj.symm
      _ = (i) ≫ ((o) ≫ (P)) := Category.assoc _ _ _
      _ = (i) ≫ ((O) ≫ (o)) := congrArg ((i) ≫ ·) (isospectralCoordinateTorus_toOrderedPoints K hn a b).symm
      _ = ((i) ≫ (O)) ≫ (o) := (Category.assoc _ _ _).symm

end Fiber

/-- The input ordered list and the two Hilbert projections determine a map to the matching. -/
theorem emptyInputMatching_hom_ext [Algebra ℚ K] {X : Scheme.{u}}
    {l r : X ⟶ emptyInputOrderedMatching K hn}
    (hIn : l ≫ pullback.fst (o) (o) = r ≫ pullback.fst (o) (o))
    (hAmbient : l ≫ emptyInputOrderedMatchingToAmbient K hn =
      r ≫ emptyInputOrderedMatchingToAmbient K hn) : l = r := by
  apply pullback.hom_ext hIn
  apply isospectral_hom_ext K hn
  · simpa only [Category.assoc, emptyInputOrderedMatchingToAmbient_snd] using
      congrArg (· ≫ pullback.snd (f) (f)) hAmbient
  · calc
      (l ≫ pullback.snd (o) (o)) ≫ (o) = l ≫ (pullback.snd (o) (o) ≫ (o)) := Category.assoc _ _ _
      _ = l ≫ (pullback.fst (o) (o) ≫ (o)) := congrArg (l ≫ ·) pullback.condition.symm
      _ = (l ≫ pullback.fst (o) (o)) ≫ (o) := (Category.assoc _ _ _).symm
      _ = (r ≫ pullback.fst (o) (o)) ≫ (o) := congrArg (· ≫ (o)) hIn
      _ = r ≫ (pullback.fst (o) (o) ≫ (o)) := Category.assoc _ _ _
      _ = r ≫ (pullback.snd (o) (o) ≫ (o)) := congrArg (r ≫ ·) pullback.condition
      _ = (r ≫ pullback.snd (o) (o)) ≫ (o) := (Category.assoc _ _ _).symm

section Pair

variable (D L : FerrersIndex.{u} n) [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

local notation "C" F => CoordinateRing K (ferrersWords F)
local notation "c" => emptyInputHilbertChart K D L R hn
local notation "H₂" => emptyInputGraphAmbientTorus K hn a b

/-- The explicit scaling of the shared chart base agrees with the actual ambient torus. -/
@[reassoc]
theorem emptyInputHilbertChart_coordinateTorus
    (hD : σ.comp (algebraMap (C D) R) =
      (algebraMap (C D) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
    (hL : σ.comp (algebraMap (C L) R) =
      (algebraMap (C L) R).comp (chartScale K (ferrersWords L) a b).toRingHom) :
    (Sσ) ≫ (c) = (c) ≫ (H₂) := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, emptyInputGraphAmbientTorus_fst, hilbertChartInputPair,
      pullback.lift_fst, pullback.lift_fst_assoc] using
      singleHilbertChart_coordinateTorus K R hn a b σ D hD
  · simpa only [Category.assoc, emptyInputGraphAmbientTorus_snd, hilbertChartInputPair,
      pullback.lift_snd, pullback.lift_snd_assoc] using
      singleHilbertChart_coordinateTorus K R hn a b σ L hL

variable [Algebra ℚ K]

local notation "A" => orderedChartFiberRing K D R
local notation "u" => Spec.algebraMap R A
local notation "i" => emptyInputOrderedFiberChart K R hn D
local notation "j" => emptyInputOrderedMatchingChart K D L R hn

end Pair

end QtSelection.Geometry.Character
