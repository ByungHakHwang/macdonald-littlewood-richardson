import QtSelection.Geometry.Character.GraphClosureEmptyNativeGraphTensorIso
import QtSelection.Geometry.Character.TripleChartTorus

/-!
# Coordinate scaling of the actual empty-input matching diagram
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication MvPolynomial

universe u

set_option backward.isDefEq.respectTransparency false

section Hilbert

variable (K : Type u) [Field K] {n : ℕ} (hn : 0 < n) (a b : Kˣ)

/-- The coordinate torus on the actual plane Hilbert scheme, with pullback
of the two coordinate functions by `a` and `b`. -/
abbrev ferrersCoordinateTorus : ferrersScheme K hn ⟶ ferrersScheme K hn :=
  coordinateChangeFerrers (namedScalePlaneEquiv K a b).symm hn

@[reassoc (attr := simp)]
theorem ferrersCoordinateTorus_toBase :
    ferrersCoordinateTorus K hn a b ≫ ferrersToBase K hn = ferrersToBase K hn :=
  affineFamilyTransformFerrersMorphism_over_base hn hn _

/-- The pullback of the actual Hilbert torus on a Ferrers chart is its
explicit chart scaling. -/
@[reassoc]
theorem ferrersChartInclusion_coordinateTorus (D : FerrersIndex.{u} n) :
    Spec.map (CommRingCat.ofHom (chartScale K (ferrersWords D) a b).toRingHom) ≫
        ferrersChartInclusion K hn D =
      ferrersChartInclusion K hn D ≫ ferrersCoordinateTorus K hn a b := by
  let C := CoordinateRing K (ferrersWords D)
  let i := AlgHom.id K C
  have h := chartAffineFamily_toFerrers hn D i
  have hId : Spec.map (CommRingCat.ofHom i.toRingHom) = 𝟙 _ := by
    change Spec.map (𝟙 _) = _
    simp
  rw [hId, Category.id_comp] at h
  have hScale := chartAffineFamily_toFerrers hn D (chartScale K (ferrersWords D) a b)
  rw [← h, ferrersCoordinateTorus, coordinateChangeFerrers, affineFamilyTransformFerrersMorphism_apply,
    coordinateChangeNatTrans_apply, ← chartAffineFamily_comp_chartScale, AlgHom.id_comp,
    hScale, h]

private theorem ferrersCoordinateTorus_comp_inverse :
    ferrersCoordinateTorus K hn a b ≫ ferrersCoordinateTorus K hn a⁻¹ b⁻¹ = 𝟙 _ := by
  rw [ferrersCoordinateTorus, ferrersCoordinateTorus, ← namedScalePlaneEquiv_symm a b,
    AlgEquiv.symm_symm, coordinateChangeFerrers_trans, AlgEquiv.symm_trans_self,
    coordinateChangeFerrers_refl]

private abbrev cycleCoordinateTorus : cycleCoefficientSpace K n ⟶ cycleCoefficientSpace K n :=
  Spec.map (CommRingCat.ofHom (cycleScale (a : K) (b : K) n).toRingHom)

/-- Scaling the actual Hilbert point induces the corresponding scaling on
the coefficients of its characteristic cycle. -/
@[reassoc]
theorem ferrersCoordinateTorus_toCycle :
    ferrersCoordinateTorus K hn a b ≫ ferrersCycleMap K hn =
      ferrersCycleMap K hn ≫ cycleCoordinateTorus K (n := n) a b := by
  let C := (glueData K ferrersWords (ferrersWords_hasOne hn)).openCover
  apply C.hom_ext
  intro D
  change ferrersChartInclusion K hn D ≫ ferrersCoordinateTorus K hn a b ≫ ferrersCycleMap K hn =
    ferrersChartInclusion K hn D ≫ ferrersCycleMap K hn ≫ cycleCoordinateTorus K (n := n) a b
  rw [← Category.assoc, ← ferrersChartInclusion_coordinateTorus,
    Category.assoc, ferrersChartInclusion_comp_ferrersCycleMap,
    ferrersChartInclusion_comp_ferrersCycleMap_assoc]
  change Spec.map (CommRingCat.ofHom (chartScale K (ferrersWords D) a b).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (cycleCoefficientHom K n (ferrersWords D)).toRingHom) =
    Spec.map (CommRingCat.ofHom (cycleCoefficientHom K n (ferrersWords D)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (cycleScale (a : K) (b : K) n).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f.toRingHom))
    (chartScale_comp_cycleCoefficientHom K D a b)

end Hilbert

section Ordered

variable (K : Type u) [Field K] {n : ℕ} (a b : Kˣ)

/-- The torus on the scheme of ordered plane points. -/
abbrev orderedPointCoordinateTorus : orderedPointSpace K n ⟶ orderedPointSpace K n :=
  Spec.map (CommRingCat.ofHom (orderedScale (a : K) (b : K) n).toRingHom)

private theorem orderedScale_comp_inverse :
    (orderedScale (a : K) (b : K) n).comp
      (orderedScale (↑a⁻¹ : K) (↑b⁻¹ : K) n) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  cases j <;> simp [AlgHom.comp_apply, orderedScale_X, CycleForm.pencilWeights, smul_smul]

private theorem orderedPointCoordinateTorus_comp_inverse :
    orderedPointCoordinateTorus K (n := n) a b ≫ orderedPointCoordinateTorus K a⁻¹ b⁻¹ = 𝟙 _ := by
  unfold orderedPointCoordinateTorus
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  calc
    _ = Spec.map (CommRingCat.ofHom (AlgHom.id K (OrderedCoordinateRing K n)).toRingHom) :=
      congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f.toRingHom)) (orderedScale_comp_inverse K a b)
    _ = _ := by
      change Spec.map (𝟙 _) = _
      simp

@[reassoc]
theorem orderedPointCoordinateTorus_toCycle :
    orderedPointCoordinateTorus K (n := n) a b ≫ orderedCycleMap K n =
      orderedCycleMap K n ≫ cycleCoordinateTorus K (n := n) a b := by
  change Spec.map (CommRingCat.ofHom (orderedScale (a : K) (b : K) n).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (orderedCycleCoefficientHom K n).toRingHom) =
    Spec.map (CommRingCat.ofHom (orderedCycleCoefficientHom K n).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (cycleScale (a : K) (b : K) n).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f.toRingHom))
    (orderedScale_comp_cycleCoefficientHom (a : K) (b : K) n)

end Ordered

section Isospectral

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) (a b : Kˣ)

local notation "p" => isospectralToHilbert K hn
local notation "o" => isospectralToOrderedPoints K hn

private theorem isospectralCoordinateTorus_compatible :
    ((p) ≫ ferrersCoordinateTorus K hn a b) ≫ ferrersCycleMap K hn =
      ((o) ≫ orderedPointCoordinateTorus K a b) ≫ orderedCycleMap K n := by
  simp only [Category.assoc, ferrersCoordinateTorus_toCycle, orderedPointCoordinateTorus_toCycle,
    isospectralToHilbert_comp_ferrersCycleMap_assoc]

/-- The actual isospectral coordinate torus scales both the Hilbert family
and its list of labelled points. -/
def isospectralCoordinateTorus : isospectralHilbertScheme K hn ⟶ isospectralHilbertScheme K hn :=
  isospectralLift K hn ((p) ≫ ferrersCoordinateTorus K hn a b) ((o) ≫ orderedPointCoordinateTorus K a b)
    (isospectralCoordinateTorus_compatible K hn a b)

@[reassoc (attr := simp)]
theorem isospectralCoordinateTorus_toHilbert :
    isospectralCoordinateTorus K hn a b ≫ (p) = (p) ≫ ferrersCoordinateTorus K hn a b :=
  isospectralLift_toHilbert K hn _ _ _

@[reassoc (attr := simp)]
theorem isospectralCoordinateTorus_toOrderedPoints :
    isospectralCoordinateTorus K hn a b ≫ (o) = (o) ≫ orderedPointCoordinateTorus K a b :=
  isospectralLift_toOrderedPoints K hn _ _ _

@[reassoc (attr := simp)]
theorem isospectralCoordinateTorus_toBase :
    isospectralCoordinateTorus K hn a b ≫ isospectralToBase K hn = isospectralToBase K hn := by
  change isospectralCoordinateTorus K hn a b ≫ (p) ≫ ferrersToBase K hn = (p) ≫ ferrersToBase K hn
  calc
    _ = (isospectralCoordinateTorus K hn a b ≫ (p)) ≫ ferrersToBase K hn :=
      (Category.assoc _ _ _).symm
    _ = ((p) ≫ ferrersCoordinateTorus K hn a b) ≫ ferrersToBase K hn :=
      congrArg (· ≫ ferrersToBase K hn) (isospectralCoordinateTorus_toHilbert K hn a b)
    _ = _ := (Category.assoc _ _ _).trans
      (congrArg ((p) ≫ ·) (ferrersCoordinateTorus_toBase K hn a b))

private theorem isospectralCoordinateTorus_comp_inverse :
    isospectralCoordinateTorus K hn a b ≫ isospectralCoordinateTorus K hn a⁻¹ b⁻¹ = 𝟙 _ := by
  apply isospectral_hom_ext K hn
  · simp only [Category.assoc, Category.id_comp, isospectralCoordinateTorus_toHilbert,
      isospectralCoordinateTorus_toHilbert_assoc, ferrersCoordinateTorus_comp_inverse, Category.comp_id]
  · simp only [Category.assoc, Category.id_comp, isospectralCoordinateTorus_toOrderedPoints,
      isospectralCoordinateTorus_toOrderedPoints_assoc, orderedPointCoordinateTorus_comp_inverse, Category.comp_id]

@[reassoc]
theorem isospectralChartInclusion_coordinateTorus (D : FerrersIndex.{u} n) :
    Spec.map (CommRingCat.ofHom (reducedOrderedChartScale K D a b)) ≫ isospectralChartInclusion K hn D =
      isospectralChartInclusion K hn D ≫ isospectralCoordinateTorus K hn a b := by
  apply isospectral_hom_ext K hn
  · let i := isospectralChartInclusion K hn D
    let j := reducedOrderedChartToChart K D
    let c := ferrersChartInclusion K hn D
    let r := Spec.map (CommRingCat.ofHom (reducedOrderedChartScale K D a b))
    let t := Spec.map (CommRingCat.ofHom (chartScale K (ferrersWords D) a b).toRingHom)
    have hw : i ≫ (p) = j ≫ c := (isospectralChartInclusion_isPullback K hn D).w
    have hrt : r ≫ j = j ≫ t := by
      dsimp only [r, j, t]
      rw [reducedOrderedChartToChart_eq, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
        (RingHom.ext (reducedOrderedChartScale_chart K D a b))
    let u := isospectralCoordinateTorus K hn a b
    let v := ferrersCoordinateTorus K hn a b
    calc
      (r ≫ i) ≫ (p) = r ≫ (i ≫ (p)) := Category.assoc r i (p)
      _ = r ≫ (j ≫ c) := congrArg (r ≫ ·) hw
      _ = (r ≫ j) ≫ c := (Category.assoc r j c).symm
      _ = (j ≫ t) ≫ c := congrArg (· ≫ c) hrt
      _ = j ≫ (t ≫ c) := Category.assoc j t c
      _ = j ≫ (c ≫ v) :=
        congrArg (j ≫ ·) (ferrersChartInclusion_coordinateTorus K hn a b D)
      _ = (j ≫ c) ≫ v := (Category.assoc j c v).symm
      _ = (i ≫ (p)) ≫ v := congrArg (· ≫ v) hw.symm
      _ = i ≫ ((p) ≫ v) := Category.assoc i (p) v
      _ = i ≫ (u ≫ (p)) :=
        congrArg (i ≫ ·) (isospectralCoordinateTorus_toHilbert K hn a b).symm
      _ = (i ≫ u) ≫ (p) := (Category.assoc i u (p)).symm
  · simp only [Category.assoc, isospectralCoordinateTorus_toOrderedPoints,
      isospectralChartInclusion_toOrderedPoints, isospectralChartInclusion_toOrderedPoints_assoc]
    unfold orderedPointCoordinateTorus
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
      (RingHom.ext (reducedOrderedChartScale_ordered K D a b))

end Isospectral

section Normalized

variable (K : Type u) [Field K] {n : ℕ} (hn : 0 < n) (a b : Kˣ)

local notation "f" => ferrersToBase K hn
local notation "s" => isospectralToBase K hn
local notation "o" => isospectralToOrderedPoints K hn
local notation "H" => ferrersCoordinateTorus K hn a b
local notation "O" => isospectralCoordinateTorus K hn a b

/-- The common coordinate torus on the surviving Hilbert pair. -/
def emptyInputGraphAmbientTorus : emptyInputGraphAmbient K hn ⟶ emptyInputGraphAmbient K hn :=
  pullback.map (f) (f) (f) (f) (H) (H) (𝟙 _) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem emptyInputGraphAmbientTorus_fst :
    emptyInputGraphAmbientTorus K hn a b ≫ pullback.fst (f) (f) = pullback.fst (f) (f) ≫ (H) := by
  simp only [emptyInputGraphAmbientTorus, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem emptyInputGraphAmbientTorus_snd :
    emptyInputGraphAmbientTorus K hn a b ≫ pullback.snd (f) (f) = pullback.snd (f) (f) ≫ (H) := by
  simp only [emptyInputGraphAmbientTorus, pullback.map, pullback.lift_snd]

@[reassoc]
theorem emptyInputGraphAmbientTorus_diagonal :
    emptyInputGraphDiagonal K hn ≫ emptyInputGraphAmbientTorus K hn a b =
      (H) ≫ emptyInputGraphDiagonal K hn := by
  apply pullback.hom_ext <;> simp [Category.assoc]

private theorem emptyInputGraphAmbientTorus_comp_inv :
    emptyInputGraphAmbientTorus K hn a b ≫ emptyInputGraphAmbientTorus K hn a⁻¹ b⁻¹ = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [Category.assoc, ferrersCoordinateTorus_comp_inverse]

/-- The ambient Hilbert pair torus is an automorphism. -/
def emptyInputGraphAmbientTorusIso : emptyInputGraphAmbient K hn ≅ emptyInputGraphAmbient K hn where
  hom := emptyInputGraphAmbientTorus K hn a b
  inv := emptyInputGraphAmbientTorus K hn a⁻¹ b⁻¹
  hom_inv_id := emptyInputGraphAmbientTorus_comp_inv K hn a b
  inv_hom_id := by simpa only [inv_inv] using emptyInputGraphAmbientTorus_comp_inv K hn a⁻¹ b⁻¹

variable [Algebra ℚ K]

/-- Scale the ordered surviving input over the full Hilbert pair. -/
def emptyInputOrderedInputsTorus : emptyInputOrderedInputs K hn ⟶ emptyInputOrderedInputs K hn :=
  pullback.map (s) (f) (s) (f) (O) (H) (𝟙 _) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputsTorus_fst :
    emptyInputOrderedInputsTorus K hn a b ≫ pullback.fst (s) (f) = pullback.fst (s) (f) ≫ (O) := by
  simp only [emptyInputOrderedInputsTorus, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputsTorus_snd :
    emptyInputOrderedInputsTorus K hn a b ≫ pullback.snd (s) (f) = pullback.snd (s) (f) ≫ (H) := by
  simp only [emptyInputOrderedInputsTorus, pullback.map, pullback.lift_snd]

@[reassoc]
theorem emptyInputOrderedInputsTorus_toAmbient :
    emptyInputOrderedInputsTorus K hn a b ≫ emptyInputOrderedInputsToAmbient K hn =
      emptyInputOrderedInputsToAmbient K hn ≫ emptyInputGraphAmbientTorus K hn a b := by
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- Simultaneous coordinate scaling on the actual ordered matching scheme. -/
def emptyInputMatchingTorus : emptyInputOrderedMatching K hn ⟶ emptyInputOrderedMatching K hn :=
  pullback.map (o) (o) (o) (o) (O) (O) (orderedPointCoordinateTorus K a b) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem emptyInputMatchingTorus_fst :
    emptyInputMatchingTorus K hn a b ≫ pullback.fst (o) (o) = pullback.fst (o) (o) ≫ (O) := by
  simp only [emptyInputMatchingTorus, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem emptyInputMatchingTorus_snd :
    emptyInputMatchingTorus K hn a b ≫ pullback.snd (o) (o) = pullback.snd (o) (o) ≫ (O) := by
  simp only [emptyInputMatchingTorus, pullback.map, pullback.lift_snd]

@[reassoc]
theorem emptyInputMatchingTorus_toInputs :
    emptyInputMatchingTorus K hn a b ≫ emptyInputOrderedMatchingToInputs K hn =
      emptyInputOrderedMatchingToInputs K hn ≫ emptyInputOrderedInputsTorus K hn a b := by
  apply pullback.hom_ext <;> simp [Category.assoc]

@[reassoc]
theorem emptyInputMatchingTorus_toAmbient :
    emptyInputMatchingTorus K hn a b ≫ emptyInputOrderedMatchingToAmbient K hn =
      emptyInputOrderedMatchingToAmbient K hn ≫ emptyInputGraphAmbientTorus K hn a b := by
  apply pullback.hom_ext <;> simp [Category.assoc]

private theorem emptyInputMatchingTorus_comp_inv :
    emptyInputMatchingTorus K hn a b ≫ emptyInputMatchingTorus K hn a⁻¹ b⁻¹ = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [Category.assoc, isospectralCoordinateTorus_comp_inverse]

/-- The matching coordinate torus is an automorphism. -/
def emptyInputMatchingTorusIso : emptyInputOrderedMatching K hn ≅ emptyInputOrderedMatching K hn where
  hom := emptyInputMatchingTorus K hn a b
  inv := emptyInputMatchingTorus K hn a⁻¹ b⁻¹
  hom_inv_id := emptyInputMatchingTorus_comp_inv K hn a b
  inv_hom_id := by simpa only [inv_inv] using emptyInputMatchingTorus_comp_inv K hn a⁻¹ b⁻¹

end Normalized

section Native

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) (a b : Kˣ)

private theorem conjugateCoordinateTorus_naturality {X X' Y Y' : Scheme.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y') (eX : X ≅ X') (eY : Y ≅ Y') (u : X' ≅ X') (v : Y' ≅ Y')
    (h : p ≫ eY.hom = eX.hom ≫ q) (huv : u.hom ≫ q = q ≫ v.hom) :
    (eX ≪≫ u ≪≫ eX.symm).hom ≫ p = p ≫ (eY ≪≫ v ≪≫ eY.symm).hom := by
  apply (cancel_mono eY.hom).mp
  have h' : eX.inv ≫ p ≫ eY.hom = q := by rw [h, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h', Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc p eY.hom, h, Category.assoc, huv]

/-- The coordinate torus on the original Hilbert triple with an empty left input. -/
def emptyLeftNativeGraphAmbientTorusIso : hilbertTriple K 0 n (0 + n) ≅ hilbertTriple K 0 n (0 + n) :=
  let e := emptyLeftNativeGraphAmbientIso K hn
  e ≪≫ emptyInputGraphAmbientTorusIso K hn a b ≪≫ e.symm

/-- The coordinate torus on the original Hilbert triple with an empty right input. -/
def emptyRightNativeGraphAmbientTorusIso : hilbertTriple K n 0 n ≅ hilbertTriple K n 0 n :=
  let e := emptyRightNativeGraphAmbientIso K hn
  e ≪≫ emptyInputGraphAmbientTorusIso K hn a b ≪≫ e.symm

/-- Coordinate torus on the original left-empty ordered matching scheme. -/
def emptyLeftNativeMatchingTorusIso : emptyLeftOrderedNativeMatching K hn ≅ emptyLeftOrderedNativeMatching K hn :=
  let e := emptyLeftOrderedNativeMatchingIso K hn
  e ≪≫ emptyInputMatchingTorusIso K hn a b ≪≫ e.symm

/-- Coordinate torus on the original right-empty ordered matching scheme. -/
def emptyRightNativeMatchingTorusIso : emptyRightOrderedNativeMatching K hn ≅ emptyRightOrderedNativeMatching K hn :=
  let e := emptyRightOrderedNativeMatchingIso K hn
  e ≪≫ emptyInputMatchingTorusIso K hn a b ≪≫ e.symm

/-- Forgetting labels on the original left-empty ordered matching commutes
with coordinate scaling. -/
@[reassoc]
theorem emptyLeftNativeMatchingTorusIso_toAmbient :
    (emptyLeftNativeMatchingTorusIso K hn a b).hom ≫ emptyLeftOrderedNativeMatchingToHilbertAmbient K hn =
      emptyLeftOrderedNativeMatchingToHilbertAmbient K hn ≫ (emptyLeftNativeGraphAmbientTorusIso K hn a b).hom := by
  apply conjugateCoordinateTorus_naturality (q := emptyInputOrderedMatchingToAmbient K hn)
  · apply (cancel_mono (emptyInputHilbertAmbientComparison K hn).hom).mp
    simp only [emptyLeftNativeGraphAmbientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact emptyLeftOrderedNativeMatchingToHilbertAmbient_normalize K hn
  · exact emptyInputMatchingTorus_toAmbient K hn a b

/-- Forgetting labels on the original right-empty ordered matching commutes
with coordinate scaling. -/
@[reassoc]
theorem emptyRightNativeMatchingTorusIso_toAmbient :
    (emptyRightNativeMatchingTorusIso K hn a b).hom ≫ emptyRightOrderedNativeMatchingToHilbertAmbient K hn =
      emptyRightOrderedNativeMatchingToHilbertAmbient K hn ≫ (emptyRightNativeGraphAmbientTorusIso K hn a b).hom := by
  apply conjugateCoordinateTorus_naturality (q := emptyInputOrderedMatchingToAmbient K hn)
  · apply (cancel_mono (emptyInputHilbertAmbientComparison K hn).hom).mp
    simp only [emptyRightNativeGraphAmbientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact emptyRightOrderedNativeMatchingToHilbertAmbient_normalize K hn
  · exact emptyInputMatchingTorus_toAmbient K hn a b

end Native

end QtSelection.Geometry.Character
