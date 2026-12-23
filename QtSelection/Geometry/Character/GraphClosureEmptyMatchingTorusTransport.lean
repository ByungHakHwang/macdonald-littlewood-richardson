import QtSelection.Geometry.Character.GraphClosureEmptyNativeTorus

/-!
# The coordinate torus on the original empty-input matching
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable MvPolynomial

universe u


section Relabel

variable (K : Type u) [Field K] {n : ℕ} (a b : Kˣ)
  (τ : Equiv.Perm (OrderedLabel.{u} n))

private theorem orderedPointCoordinateTorus_commutes_relabel :
    orderedPointCoordinateTorus K a b ≫ orderedPointRelabel K τ =
      orderedPointRelabel K τ ≫ orderedPointCoordinateTorus K a b := by
  unfold orderedPointCoordinateTorus orderedPointRelabel
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun v ↦ Spec.map (CommRingCat.ofHom v))
  apply MvPolynomial.ringHom_ext
  · intro k
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, rename_C]
  · rintro ⟨i, j⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      rename_X, orderedScale_X, map_smul]

variable [Algebra ℚ K] (hn : 0 < n)

private theorem isospectralCoordinateTorus_commutes_relabel :
    isospectralCoordinateTorus K hn a b ≫ (isospectralRelabelIso K hn τ).hom =
      (isospectralRelabelIso K hn τ).hom ≫ isospectralCoordinateTorus K hn a b := by
  apply isospectral_hom_ext K hn
  · simp only [Category.assoc, isospectralRelabelIso_hom_toHilbert, isospectralRelabelIso_hom_toHilbert_assoc,
      isospectralCoordinateTorus_toHilbert]
  · simp only [Category.assoc, isospectralRelabelIso_hom_toOrderedPoints,
      isospectralRelabelIso_hom_toOrderedPoints_assoc, isospectralCoordinateTorus_toOrderedPoints,
      isospectralCoordinateTorus_toOrderedPoints_assoc, orderedPointCoordinateTorus_commutes_relabel K a b τ]

/-- Coordinate scaling of the matching commutes with simultaneous relabelling. -/
@[reassoc]
theorem emptyInputMatchingTorus_commutes_relabel :
    emptyInputMatchingTorus K hn a b ≫ emptyInputOrderedMatchingRelabel K hn τ =
      emptyInputOrderedMatchingRelabel K hn τ ≫ emptyInputMatchingTorus K hn a b := by
  apply pullback.hom_ext <;> simp only [Category.assoc, emptyInputMatchingTorus_fst,
    emptyInputMatchingTorus_fst_assoc, emptyInputMatchingTorus_snd, emptyInputMatchingTorus_snd_assoc,
    emptyInputOrderedMatchingRelabel_fst, emptyInputOrderedMatchingRelabel_fst_assoc,
    emptyInputOrderedMatchingRelabel_snd, emptyInputOrderedMatchingRelabel_snd_assoc,
    isospectralCoordinateTorus_commutes_relabel K a b τ hn]

end Relabel

section Transport

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) (a b : Kˣ)
  {W : Scheme.{u}} (e : W ≅ emptyInputOrderedMatching K hn)

local notation "M" => emptyInputMatchingTorus K hn a b
local notation "H" => emptyInputGraphAmbientTorus K hn a b
local notation "πₑ" => emptyInputMatchingToNormalizedAmbient K hn e

/-- The coordinate scaling on an original matching via its normalization isomorphism. -/
def emptyInputMatchingTorusViaIso : W ⟶ W := e.hom ≫ (M) ≫ e.inv

@[reassoc (attr := simp)]
theorem emptyInputMatchingTorusViaIso_hom :
    emptyInputMatchingTorusViaIso K hn a b e ≫ e.hom = e.hom ≫ (M) := by
  simp only [emptyInputMatchingTorusViaIso, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem emptyInputMatchingTorusViaIso_toAmbient :
    emptyInputMatchingTorusViaIso K hn a b e ≫ (πₑ) = (πₑ) ≫ (H) := by
  simp only [emptyInputMatchingToNormalizedAmbient, emptyInputMatchingTorusViaIso_hom_assoc,
    Category.assoc, emptyInputMatchingTorus_toAmbient]

@[reassoc]
theorem emptyInputMatchingTorusViaIso_commutes_relabel (τ : Equiv.Perm (OrderedLabel.{u} n)) :
    emptyInputMatchingTorusViaIso K hn a b e ≫ emptyInputMatchingRelabelViaIso K hn e τ =
      emptyInputMatchingRelabelViaIso K hn e τ ≫ emptyInputMatchingTorusViaIso K hn a b e := by
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, emptyInputMatchingTorusViaIso_hom, emptyInputMatchingTorusViaIso_hom_assoc,
    emptyInputMatchingRelabelViaIso_hom, emptyInputMatchingRelabelViaIso_hom_assoc]
  exact congrArg (e.hom ≫ ·) (emptyInputMatchingTorus_commutes_relabel K a b τ hn)

variable (D L : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "I" => singleOrderedChartMatchingIdeal K D L R
local notation "Q" => A ⧸ I
local notation "j" => emptyInputOrderedMatchingChart K D L R hn
local notation "c" => emptyInputHilbertChart K D L R hn
local notation "v" => Spec.algebraMap R Q

/-- The affine matching chart on the original matching via its normalization. -/
abbrev emptyInputOrderedMatchingChartViaIso : Spec (CommRingCat.of Q) ⟶ W := (j) ≫ e.inv

/-- The chart remains Cartesian on the original matching. -/
theorem emptyInputOrderedMatchingChartViaIso_isPullback :
    IsPullback (v) (emptyInputOrderedMatchingChartViaIso K hn e D L R) (c) (πₑ) := by
  have he : IsPullback (𝟙 _) ((j) ≫ e.inv) (j) e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  simpa only [Category.id_comp] using he.paste_horiz (emptyInputOrderedMatchingChart_isPullback K D L R hn)

end Transport

section OriginalAmbient

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n)
  {W X : Scheme.{u}} (e : W ≅ emptyInputOrderedMatching K hn)
  (eX : X ≅ emptyInputGraphAmbient K hn) (p : W ⟶ X)
  (D L : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "I" => singleOrderedChartMatchingIdeal K D L R
local notation "Q" => A ⧸ I
local notation "c" => emptyInputHilbertChart K D L R hn
local notation "j" => emptyInputOrderedMatchingChartViaIso K hn e D L R
local notation "v" => Spec.algebraMap R Q
local notation "πₑ" => emptyInputMatchingToNormalizedAmbient K hn e

/-- The ambient open affine chart transported to the original Hilbert triple. -/
abbrev emptyInputHilbertChartViaIso : Spec (CommRingCat.of R) ⟶ X := (c) ≫ eX.inv

local notation "c₀" => emptyInputHilbertChartViaIso K hn eX D L R

instance [IsOpenImmersion (c)] : IsOpenImmersion (c₀) := by
  unfold emptyInputHilbertChartViaIso
  infer_instance

/-- The native matching chart is Cartesian over the original Hilbert ambient. -/
theorem emptyInputOrderedMatchingChartViaIso_native_isPullback (hp : p ≫ eX.hom = (πₑ)) :
    IsPullback (v) (j) (c₀) p := by
  have h := emptyInputOrderedMatchingChartViaIso_isPullback K hn e D L R
  have hb : IsPullback p (𝟙 _) eX.hom (πₑ) := IsPullback.of_vert_isIso ⟨by simpa only [Category.id_comp] using hp⟩
  have hw : (v) ≫ (c₀) = (j) ≫ p := by
    apply (cancel_mono eX.hom).mp
    simpa only [emptyInputHilbertChartViaIso, Category.assoc, Iso.inv_hom_id, Category.comp_id, hp] using h.w
  refine IsPullback.of_bot (t := hb) ?_ hw
  simpa only [emptyInputHilbertChartViaIso, Category.comp_id, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using h

variable (a b : Kˣ)

/-- The original ambient coordinate map via its Hilbert normalization. -/
def emptyInputGraphAmbientTorusViaIso : X ⟶ X :=
  eX.hom ≫ emptyInputGraphAmbientTorus K hn a b ≫ eX.inv

omit [Algebra ℚ K] in
/-- The affine scaling square after transport back to the original Hilbert ambient. -/
theorem emptyInputHilbertChartViaIso_coordinateTorus (σ : R →+* R)
    (hσ : Spec.map (CommRingCat.ofHom σ) ≫ (c) = (c) ≫ emptyInputGraphAmbientTorus K hn a b) :
    Spec.map (CommRingCat.ofHom σ) ≫ (c₀) = (c₀) ≫ emptyInputGraphAmbientTorusViaIso K hn eX a b := by
  apply (cancel_mono eX.hom).mp
  simpa only [emptyInputHilbertChartViaIso, emptyInputGraphAmbientTorusViaIso, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using hσ

end OriginalAmbient

section NativeBranches

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)

theorem emptyLeftOrderedNativeMatching_normalizedGraphAmbient :
    emptyLeftOrderedNativeMatchingToHilbertAmbient K hn ≫ (emptyLeftNativeGraphAmbientIso K hn).hom =
      emptyInputMatchingToNormalizedAmbient K hn (emptyLeftOrderedNativeMatchingIso K hn) := by
  apply (cancel_mono (emptyInputHilbertAmbientComparison K hn).hom).mp
  simp only [emptyLeftNativeGraphAmbientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact emptyLeftOrderedNativeMatchingToHilbertAmbient_normalize K hn

theorem emptyRightOrderedNativeMatching_normalizedGraphAmbient :
    emptyRightOrderedNativeMatchingToHilbertAmbient K hn ≫ (emptyRightNativeGraphAmbientIso K hn).hom =
      emptyInputMatchingToNormalizedAmbient K hn (emptyRightOrderedNativeMatchingIso K hn) := by
  apply (cancel_mono (emptyInputHilbertAmbientComparison K hn).hom).mp
  simp only [emptyRightNativeGraphAmbientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact emptyRightOrderedNativeMatchingToHilbertAmbient_normalize K hn

end NativeBranches

end QtSelection.Geometry.Character
