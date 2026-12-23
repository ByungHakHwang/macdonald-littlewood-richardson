import QtSelection.Geometry.Character.HaimanTautologicalTensorQuotient
import QtSelection.Geometry.Character.HaimanIsospectralSignSections

/-!
# Label evaluation into the invariant direct image

Pullback of functions along one label on the isospectral Hilbert scheme lands
in the invariant subsheaf for the stabilizer of that label.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u


variable (K : Type u) [Field K] [CharZero K] (k : ℕ)

local notation "n" => k + 1
local notation "hn" => Nat.succ_pos k
local notation "H" => hilbertScheme K n
local notation "a" => hilbertToBase K n
local notation "e" => isospectralToTautologicalLabel K k
local notation "I" => hilbertUniversalFamilyIdeal K a (𝟙 (H))
local notation "P" => isospectralStructureDirectImage K hn

private abbrev HilbertLabel (_ : Type u) (m : ℕ) := OrderedLabel.{u} m
local notation "L" => HilbertLabel K n

omit [CharZero K] in
private theorem orderedPointRelabel_tautologicalLabelProjection (σ : Equiv.Perm L) (i : L) :
    orderedPointRelabel K σ ≫ orderedTautologicalLabelProjection K k i =
      orderedTautologicalLabelProjection K k (σ i) := by
  unfold orderedPointRelabel orderedTautologicalLabelProjection
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let renameLabels : OrderedCoordinateRing K n →ₐ[K] OrderedCoordinateRing K n :=
    MvPolynomial.rename (fun j : L × Bool ↦ (σ j.1, j.2))
  let labelCoordinates (j : L) : Plane (R := K) →ₐ[K] OrderedCoordinateRing K n :=
    MvPolynomial.rename (fun v : PlaneVar ↦ (j, match v with | .x => false | .y => true))
  have h : renameLabels.comp (labelCoordinates i) = labelCoordinates (σ i) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [renameLabels, labelCoordinates, AlgHom.comp_apply, MvPolynomial.rename_X]
  exact congrArg (fun f : Plane (R := K) →+* OrderedCoordinateRing K n ↦
    Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun x ↦ DFunLike.congr_fun h x)

/-- Relabelling the ordered scheme relabels the point evaluated in the
universal family. -/
@[reassoc]
theorem isospectralRelabelIso_hom_toTautologicalLabel (σ : Equiv.Perm L) (i : L) :
    (isospectralRelabelIso K hn σ).hom ≫ (e) i = (e) (σ i) := by
  apply (cancel_mono (I).subschemeι).mp
  rw [Category.assoc, isospectralToTautologicalLabel_comp_ambient,
    isospectralToTautologicalLabel_comp_ambient]
  apply pullback.hom_ext
  · simp only [Category.assoc, isospectralTautologicalLabelAmbient, pullback.lift_fst,
      isospectralRelabelIso_hom_toHilbert]
  · simp only [Category.assoc, isospectralTautologicalLabelAmbient, pullback.lift_snd,
      isospectralRelabelIso_hom_toOrderedPoints_assoc,
      orderedPointRelabel_tautologicalLabelProjection]

/-- The universal-family algebra as a native module sheaf on the Hilbert scheme. -/
abbrev hilbertTautologicalStructureDirectImage : (H).Modules :=
  hilbertTautologicalModule K a (𝟙 (H))

local notation "B" => hilbertTautologicalStructureDirectImage K k

/-- Evaluate universal-family functions at an ordered label. -/
def isospectralTautologicalLabelPullback (i : L) : (B) ⟶ (P) :=
  structurePushforwardMapOver ((e) i) (isospectralToTautologicalLabel_comp_base K k i)

/-- Restrict the action on the ordered structure algebra to the stabilizer
of the specified label. -/
abbrev isospectralLabelStabilizerAction (i : L) (σ : orderedChartLabelStabilizer i) : End (P) :=
  isospectralStructureDirectImageAction K hn σ.val

/-- The native subsheaf of stabilizer-invariant functions. -/
abbrev isospectralLabelInvariantSheaf (i : L) : (H).Modules :=
  schemeModuleSignEigensheaf (isospectralLabelStabilizerAction K k i) (fun _ ↦ 1)

private theorem isospectralTautologicalLabelPullback_fixed (i : L)
    (σ : orderedChartLabelStabilizer i) :
    isospectralTautologicalLabelPullback K k i ≫
        (isospectralLabelStabilizerAction K k i σ).asHom =
      isospectralTautologicalLabelPullback K k i := by
  change structurePushforwardMapOver ((e) i) (isospectralToTautologicalLabel_comp_base K k i) ≫
      structurePushforwardMapOver (isospectralRelabelIso K hn σ.val).hom
        (isospectralRelabelIso_hom_toHilbert K hn σ.val) =
    structurePushforwardMapOver ((e) i) (isospectralToTautologicalLabel_comp_base K k i)
  rw [← structurePushforwardMapOver_comp]
  have h : (isospectralRelabelIso K hn σ.val).hom ≫ (e) i = (e) i :=
    (isospectralRelabelIso_hom_toTautologicalLabel K k σ.val i).trans
      (congrArg (e) (show σ.val i = i from σ.property))
  exact structurePushforwardMapOver_congr h _ _

/-- Label evaluation with values in stabilizer invariants. -/
def isospectralTautologicalLabelToInvariant (i : L) : (B) ⟶ isospectralLabelInvariantSheaf K k i :=
  schemeModuleSignEigensheafLift (isospectralLabelStabilizerAction K k i) (fun _ ↦ 1)
    (isospectralTautologicalLabelPullback K k i) (by
      intro σ
      rw [one_zsmul, isospectralTautologicalLabelPullback_fixed])

/-- Composing invariant label evaluation with the inclusion is the actual
pullback of functions. -/
@[reassoc (attr := simp)]
theorem isospectralTautologicalLabelToInvariant_ι (i : L) :
    isospectralTautologicalLabelToInvariant K k i ≫
        schemeModuleSignEigensheafι (isospectralLabelStabilizerAction K k i) (fun _ ↦ 1) =
      isospectralTautologicalLabelPullback K k i :=
  schemeModuleSignEigensheafLift_ι _ _ _ _

end QtSelection.Geometry.Character
