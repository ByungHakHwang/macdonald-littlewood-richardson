import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualCompatibility

/-!
# The two presentations of the nested isospectral Hilbert scheme

The first presentation orders the smaller member of the nested flag.
Appending the scalar residual point gives the equivalent presentation
using the ordering of the larger member and its specified last label.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (S : Type u) [CommRing S] [Algebra ℚ S] (k : ℕ)

local notation "N" => nestedHilbertScheme S (k + 1) ((k + 1) + 1)
local notation "p₁" => nestedHilbertFirstProjection S (k + 1) ((k + 1) + 1)
local notation "p₂" => nestedHilbertSecondProjection S (k + 1) ((k + 1) + 1)
local notation "h₁" => Nat.succ_pos k
local notation "h₂" => Nat.succ_pos (k + 1)
local notation "q₁" => isospectralToHilbert S h₁
local notation "q₂" => isospectralToHilbert S h₂
local notation "ord₁" => isospectralToOrderedPoints S h₁
local notation "ord₂" => isospectralToOrderedPoints S h₂
local notation "res" => nestedHilbertResidualToPlane S (k + 1)
local notation "last" => orderedLastPointMap S (k + 1)
local notation "first" => orderedFirstBlockMap S (k + 1) 1
local notation "X₂" => isospectralHilbertScheme S h₂

/-- Haiman's definition, the reduced pullback along the smaller Hilbert projection. -/
abbrev orderedNestedFirstScheme : Scheme.{u} := schemeReduction (pullback (p₁) (q₁))

local notation "Y₁" => orderedNestedFirstScheme S k
local notation "Y₂" => orderedNestedResidualScheme S (k + 1)

/-- Forget the ordering in the smaller-member presentation. -/
abbrev orderedNestedFirstToNested : Y₁ ⟶ N := schemeReductionι _ ≫ pullback.fst (p₁) (q₁)

/-- The smaller ordered member of the flag. -/
abbrev orderedNestedFirstToSmall : Y₁ ⟶ isospectralHilbertScheme S h₁ :=
  schemeReductionι _ ≫ pullback.snd (p₁) (q₁)

local notation "a₁" => orderedNestedFirstToNested S k
local notation "x₁" => orderedNestedFirstToSmall S k
local notation "o₁" => (x₁ ≫ ord₁)

@[reassoc]
theorem orderedNestedFirst_toHilbert : a₁ ≫ p₁ = x₁ ≫ q₁ := by
  simp only [Category.assoc, pullback.condition]

private theorem orderedNestedFirst_order_overBase :
    o₁ ≫ orderedPointToBase S (k + 1) = a₁ ≫ p₁ ≫ hilbertToBase S (k + 1) := by
  rw [Category.assoc x₁, isospectralToOrderedPoints_comp_toBase, ← Category.assoc a₁,
    orderedNestedFirst_toHilbert]
  rfl

/-- Adjoin the residual label to the smaller ordered tuple. -/
def orderedNestedFirstFullOrder : Y₁ ⟶ orderedPointSpace S ((k + 1) + 1) :=
  orderedNestedAppend S k a₁ o₁ (orderedNestedFirst_order_overBase S k)

local notation "all₁" => orderedNestedFirstFullOrder S k

@[reassoc (attr := simp)]
theorem orderedNestedFirstFullOrder_first : all₁ ≫ first = o₁ :=
  orderedNestedAppend_firstBlock S k _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedFirstFullOrder_last : all₁ ≫ last = a₁ ≫ res :=
  orderedNestedAppend_lastPoint S k _ _ _

private theorem orderedNestedFirstFullOrder_compatible :
    (a₁ ≫ p₂) ≫ ferrersCycleMap S h₂ = all₁ ≫ orderedCycleMap S ((k + 1) + 1) := by
  rw [Category.assoc a₁]
  apply (orderedNestedAppend_cycleCompatibility_iff S k a₁ o₁ (orderedNestedFirst_order_overBase S k)).mpr
  rw [← Category.assoc a₁, orderedNestedFirst_toHilbert, Category.assoc x₁,
    isospectralToHilbert_comp_ferrersCycleMap, ← Category.assoc x₁]

/-- The natural proper projection from Haiman's presentation to the larger ordered member. -/
def orderedNestedFirstToLarge : Y₁ ⟶ X₂ :=
  isospectralLift S h₂ (a₁ ≫ p₂) all₁ (orderedNestedFirstFullOrder_compatible S k)

local notation "g₁" => orderedNestedFirstToLarge S k

@[reassoc (attr := simp)]
theorem orderedNestedFirstToLarge_toHilbert : g₁ ≫ q₂ = a₁ ≫ p₂ :=
  isospectralLift_toHilbert S h₂ _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedFirstToLarge_toOrdered : g₁ ≫ ord₂ = all₁ :=
  isospectralLift_toOrderedPoints S h₂ _ _ _

private theorem orderedNestedFirst_residual_compatible :
    g₁ ≫ isospectralToResidualAmbient S (k + 1) = a₁ ≫ nestedHilbertToPlaneResidualAmbient S (k + 1) := by
  apply pullback.hom_ext
  · rw [Category.assoc g₁, isospectralToResidualAmbient_fst,
      Category.assoc a₁, nestedHilbertToPlaneResidualAmbient_fst, orderedNestedFirstToLarge_toHilbert]
  · rw [Category.assoc g₁, isospectralToResidualAmbient_snd,
      Category.assoc a₁, nestedHilbertToPlaneResidualAmbient_snd,
      ← Category.assoc g₁, orderedNestedFirstToLarge_toOrdered, orderedNestedFirstFullOrder_last]

/-- Convert the smaller-member presentation to the last-label presentation. -/
def orderedNestedFirstToResidual : Y₁ ⟶ Y₂ :=
  liftToSchemeReduction (pullback.lift g₁ a₁ (orderedNestedFirst_residual_compatible S k))

/-- Forget the ordering in the last-label presentation. -/
abbrev orderedNestedResidualToNested : Y₂ ⟶ N := schemeReductionι _ ≫
  pullback.snd (isospectralToResidualAmbient S (k + 1)) (nestedHilbertToPlaneResidualAmbient S (k + 1))

local notation "a₂" => orderedNestedResidualToNested S k
local notation "g₂" => orderedNestedResidualProjection S (k + 1)
local notation "all₂" => (g₂ ≫ ord₂)

@[reassoc (attr := simp)]
theorem orderedNestedFirstToResidual_toNested : orderedNestedFirstToResidual S k ≫ a₂ = a₁ := by
  simp only [orderedNestedFirstToResidual, liftToSchemeReduction_comp_assoc, pullback.lift_snd]

@[reassoc (attr := simp)]
theorem orderedNestedFirstToResidual_toLarge : orderedNestedFirstToResidual S k ≫ g₂ = g₁ := by
  simp only [orderedNestedFirstToResidual, liftToSchemeReduction_comp_assoc, pullback.lift_fst]

private theorem orderedNestedResidual_compatible :
    g₂ ≫ isospectralToResidualAmbient S (k + 1) = a₂ ≫ nestedHilbertToPlaneResidualAmbient S (k + 1) := by
  simp only [Category.assoc, pullback.condition]

@[reassoc]
theorem orderedNestedResidualToLarge_toHilbert : g₂ ≫ q₂ = a₂ ≫ p₂ := by
  let j := pullback.fst (hilbertToBase S ((k + 1) + 1)) (Spec.algebraMap S (MvPolynomial QuadraticChart.PlaneVar S))
  calc
    g₂ ≫ q₂ = (g₂ ≫ isospectralToResidualAmbient S (k + 1)) ≫ j :=
      ((Category.assoc g₂ _ _).trans
        (congrArg (g₂ ≫ ·) (isospectralToResidualAmbient_fst S (k + 1)))).symm
    _ = (a₂ ≫ nestedHilbertToPlaneResidualAmbient S (k + 1)) ≫ j :=
      congrArg (· ≫ j) (orderedNestedResidual_compatible S k)
    _ = a₂ ≫ p₂ := (Category.assoc _ _ _).trans
      (congrArg (a₂ ≫ ·) (nestedHilbertToPlaneResidualAmbient_fst S (k + 1)))

@[reassoc]
theorem orderedNestedResidualToLarge_last : all₂ ≫ last = a₂ ≫ res := by
  let j := pullback.snd (hilbertToBase S ((k + 1) + 1)) (Spec.algebraMap S (MvPolynomial QuadraticChart.PlaneVar S))
  calc
    all₂ ≫ last = (g₂ ≫ isospectralToResidualAmbient S (k + 1)) ≫ j :=
      (Category.assoc g₂ _ _).trans
        ((congrArg (g₂ ≫ ·) (isospectralToResidualAmbient_snd S (k + 1))).symm.trans
          (Category.assoc g₂ _ _).symm)
    _ = (a₂ ≫ nestedHilbertToPlaneResidualAmbient S (k + 1)) ≫ j :=
      congrArg (· ≫ j) (orderedNestedResidual_compatible S k)
    _ = a₂ ≫ res := (Category.assoc _ _ _).trans
      (congrArg (a₂ ≫ ·) (nestedHilbertToPlaneResidualAmbient_snd S (k + 1)))

local notation "o₂" => (all₂ ≫ first)

private theorem orderedNestedResidualFirstOrder_overBase :
    o₂ ≫ orderedPointToBase S (k + 1) = a₂ ≫ p₁ ≫ hilbertToBase S (k + 1) := by
  calc
    o₂ ≫ orderedPointToBase S (k + 1) = all₂ ≫ orderedPointToBase S ((k + 1) + 1) :=
      (Category.assoc _ _ _).trans
        (congrArg (all₂ ≫ ·) (orderedFirstBlockMap_comp_toBase S (k + 1) 1))
    _ = (g₂ ≫ q₂) ≫ hilbertToBase S ((k + 1) + 1) :=
      (Category.assoc _ _ _).trans
        ((congrArg (g₂ ≫ ·) (isospectralToOrderedPoints_comp_toBase S h₂)).trans
          (Category.assoc _ _ _).symm)
    _ = a₂ ≫ p₁ ≫ hilbertToBase S (k + 1) :=
      (congrArg (· ≫ hilbertToBase S ((k + 1) + 1)) (orderedNestedResidualToLarge_toHilbert S k)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (a₂ ≫ ·) (nestedHilbertFirstProjection_comp_base S (k + 1) ((k + 1) + 1)).symm))

private theorem orderedNestedResidualFirstOrder_compatible :
    (a₂ ≫ p₁) ≫ ferrersCycleMap S h₁ = o₂ ≫ orderedCycleMap S (k + 1) := by
  rw [Category.assoc a₂]
  let hp := orderedNestedResidualFirstOrder_overBase S k
  apply (orderedNestedAppend_cycleCompatibility_iff S k a₂ o₂ hp).mp
  rw [orderedNestedAppend_eq_of_firstBlock_lastPoint S k a₂ o₂ hp all₂ rfl (orderedNestedResidualToLarge_last S k),
    ← Category.assoc a₂, ← orderedNestedResidualToLarge_toHilbert, Category.assoc (g₂),
    isospectralToHilbert_comp_ferrersCycleMap, ← Category.assoc (g₂)]

/-- The smaller ordered member recovered from the larger ordered flag. -/
def orderedNestedResidualToSmall : Y₂ ⟶ isospectralHilbertScheme S h₁ :=
  isospectralLift S h₁ (a₂ ≫ p₁) o₂ (orderedNestedResidualFirstOrder_compatible S k)

local notation "x₂" => orderedNestedResidualToSmall S k

@[reassoc (attr := simp)]
theorem orderedNestedResidualToSmall_toHilbert : x₂ ≫ q₁ = a₂ ≫ p₁ :=
  isospectralLift_toHilbert S h₁ _ _ _

@[reassoc (attr := simp)]
theorem orderedNestedResidualToSmall_toOrdered : x₂ ≫ ord₁ = o₂ :=
  isospectralLift_toOrderedPoints S h₁ _ _ _

/-- Convert the last-label presentation back to the smaller-member presentation. -/
def orderedNestedResidualToFirst : Y₂ ⟶ Y₁ :=
  liftToSchemeReduction (pullback.lift a₂ x₂ (orderedNestedResidualToSmall_toHilbert S k).symm)

@[reassoc (attr := simp)]
theorem orderedNestedResidualToFirst_toNested : orderedNestedResidualToFirst S k ≫ a₁ = a₂ := by
  simp only [orderedNestedResidualToFirst, liftToSchemeReduction_comp_assoc, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem orderedNestedResidualToFirst_toSmall : orderedNestedResidualToFirst S k ≫ x₁ = x₂ := by
  simp only [orderedNestedResidualToFirst, liftToSchemeReduction_comp_assoc, pullback.lift_snd]

private theorem orderedNestedFirst_hom_ext {T : Scheme.{u}} {f g : T ⟶ Y₁}
    (hN : f ≫ a₁ = g ≫ a₁) (hP : f ≫ o₁ = g ≫ o₁) : f = g := by
  have hx : f ≫ x₁ = g ≫ x₁ := by
    apply isospectral_hom_ext S h₁
    · have h (i : T ⟶ Y₁) : (i ≫ x₁) ≫ q₁ = (i ≫ a₁) ≫ p₁ :=
        (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (orderedNestedFirst_toHilbert S k).symm).trans
          (Category.assoc _ _ _).symm)
      rw [h f, h g, hN]
    · exact (Category.assoc f _ _).trans (hP.trans (Category.assoc g _ _).symm)
  apply (cancel_mono (schemeReductionι (pullback (p₁) (q₁)))).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using hN
  · simpa only [Category.assoc] using hx

private theorem orderedNestedResidual_hom_ext {T : Scheme.{u}} {f g : T ⟶ Y₂}
    (hN : f ≫ a₂ = g ≫ a₂) (hP : f ≫ all₂ = g ≫ all₂) : f = g := by
  have hx : f ≫ g₂ = g ≫ g₂ := by
    apply isospectral_hom_ext S h₂
    · have h (i : T ⟶ Y₂) : (i ≫ g₂) ≫ q₂ = (i ≫ a₂) ≫ p₂ :=
        (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (orderedNestedResidualToLarge_toHilbert S k)).trans
          (Category.assoc _ _ _).symm)
      rw [h f, h g, hN]
    · exact (Category.assoc f _ _).trans (hP.trans (Category.assoc g _ _).symm)
  apply (cancel_mono (schemeReductionι (orderedNestedResidualRaw S (k + 1)))).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using hx
  · simpa only [Category.assoc] using hN

private theorem orderedNestedResidualToFirst_fullOrder : orderedNestedResidualToFirst S k ≫ all₁ = all₂ := by
  let f := orderedNestedResidualToFirst S k
  let : IsIso (orderedBlockSplitMap S (k + 1) 1) := (orderedAppendIso S (k + 1) 1).isIso_inv
  apply (cancel_mono (orderedBlockSplitMap S (k + 1) 1)).mp
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedBlockSplitMap_fst]
    exact (congrArg (f ≫ ·) (orderedNestedFirstFullOrder_first S k)).trans
      ((Category.assoc f x₁ ord₁).symm.trans
        ((congrArg (· ≫ ord₁) (orderedNestedResidualToFirst_toSmall S k)).trans
          (orderedNestedResidualToSmall_toOrdered S k)))
  · simp only [Category.assoc, orderedBlockSplitMap_snd]
    apply (cancel_mono (orderedSingletonPlaneIso S).hom).mp
    simp only [Category.assoc, orderedSecondBlockMap_comp_orderedSingletonPlaneIso]
    exact (congrArg (f ≫ ·) (orderedNestedFirstFullOrder_last S k)).trans
      ((Category.assoc f a₁ res).symm.trans
        ((congrArg (· ≫ res) (orderedNestedResidualToFirst_toNested S k)).trans
          (orderedNestedResidualToLarge_last S k).symm))

/-- The exact equivalence between Haiman's reduced pullback definition and the
last-label presentation of the ordered nested Hilbert scheme. -/
def orderedNestedPresentationsIso : Y₁ ≅ Y₂ where
  hom := orderedNestedFirstToResidual S k
  inv := orderedNestedResidualToFirst S k
  hom_inv_id := by
    let f := orderedNestedFirstToResidual S k
    let g := orderedNestedResidualToFirst S k
    apply orderedNestedFirst_hom_ext S k
    · change (f ≫ g) ≫ a₁ = (𝟙 _) ≫ a₁
      calc
        (f ≫ g) ≫ a₁ = f ≫ a₂ := (Category.assoc _ _ _).trans
          (congrArg (f ≫ ·) (orderedNestedResidualToFirst_toNested S k))
        _ = (𝟙 _) ≫ a₁ := (orderedNestedFirstToResidual_toNested S k).trans (Category.id_comp _).symm
    · change (f ≫ g) ≫ o₁ = (𝟙 _) ≫ o₁
      calc
        (f ≫ g) ≫ o₁ = (f ≫ (g ≫ x₁)) ≫ ord₁ := by
          simp only [Category.assoc]
        _ = f ≫ o₂ := ((congrArg (fun b ↦ (f ≫ b) ≫ ord₁) (orderedNestedResidualToFirst_toSmall S k)).trans
          ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (orderedNestedResidualToSmall_toOrdered S k))))
        _ = ((f ≫ g₂) ≫ ord₂) ≫ first := by
          simp only [Category.assoc]
        _ = (g₁ ≫ ord₂) ≫ first :=
          congrArg (fun b ↦ (b ≫ ord₂) ≫ first) (orderedNestedFirstToResidual_toLarge S k)
        _ = all₁ ≫ first := congrArg (· ≫ first) (orderedNestedFirstToLarge_toOrdered S k)
        _ = (𝟙 _) ≫ o₁ := (orderedNestedFirstFullOrder_first S k).trans (Category.id_comp _).symm
  inv_hom_id := by
    let f := orderedNestedFirstToResidual S k
    let g := orderedNestedResidualToFirst S k
    apply orderedNestedResidual_hom_ext S k
    · change (g ≫ f) ≫ a₂ = (𝟙 _) ≫ a₂
      calc
        (g ≫ f) ≫ a₂ = g ≫ a₁ := (Category.assoc _ _ _).trans
          (congrArg (g ≫ ·) (orderedNestedFirstToResidual_toNested S k))
        _ = (𝟙 _) ≫ a₂ := (orderedNestedResidualToFirst_toNested S k).trans (Category.id_comp _).symm
    · change (g ≫ f) ≫ all₂ = (𝟙 _) ≫ all₂
      calc
        (g ≫ f) ≫ all₂ = (g ≫ (f ≫ g₂)) ≫ ord₂ := by
          simp only [Category.assoc]
        _ = g ≫ all₁ := (congrArg (fun b ↦ (g ≫ b) ≫ ord₂) (orderedNestedFirstToResidual_toLarge S k)).trans
          ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (orderedNestedFirstToLarge_toOrdered S k)))
        _ = (𝟙 _) ≫ all₂ := (orderedNestedResidualToFirst_fullOrder S k).trans (Category.id_comp _).symm

@[reassoc (attr := simp)]
theorem orderedNestedPresentationsIso_hom_toLarge : (orderedNestedPresentationsIso S k).hom ≫ g₂ = g₁ :=
  orderedNestedFirstToResidual_toLarge S k

instance : IsProper (orderedNestedFirstToLarge S k) := by
  rw [← orderedNestedPresentationsIso_hom_toLarge]
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
