import QtSelection.Geometry.Character.HaimanIsospectralSignSections
import QtSelection.Geometry.Character.HaimanTautologicalTensorQuotient

/-!
# Label evaluation on the actual tautological chart sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K : Type u) [Field K] (k : ℕ) (D : FerrersIndex.{u} (k + 1))

local notation "hn" => Nat.succ_pos k
local notation "X" => hilbertScheme K (k + 1)
local notation "a" => hilbertToBase K (k + 1)
local notation "Z" => hilbertUniversalFamilyScheme K a (𝟙 (X))
local notation "π" => hilbertUniversalFamilyToBase K a (𝟙 (X))
local notation "Coeff" => CoordinateRing K (ferrersWords D)
local notation "Q" => Plane (R := Coeff) ⧸ orderedChartTautologicalIdeal K D
local notation "j" => ferrersChartInclusion K hn D
local notation "U" => (j).opensRange

/-- The actual tautological family chart obtained from the Ferrers pullback isomorphism. -/
def tautologicalFamilyFerrersChartInclusion : Spec (CommRingCat.of Q) ⟶ Z :=
  (tautologicalFamilyChartPullbackIso K k D).hom.left ≫ pullback.fst (π) (j)

private theorem tautologicalFamilyFerrersChart_pullbackSnd :
    (tautologicalFamilyChartPullbackIso K k D).hom.left ≫ pullback.snd (π) (j) =
      Spec.algebraMap Coeff Q :=
  (tautologicalFamilyChartPullbackIso K k D).hom.w

/-- The spectrum of the tautological chart quotient is Cartesian over the Ferrers chart. -/
theorem tautologicalFamilyFerrersChart_isPullback :
    IsPullback (Spec.algebraMap Coeff Q) (tautologicalFamilyFerrersChartInclusion K k D) (j) (π) := by
  let e : Spec (CommRingCat.of Q) ≅ pullback (π) (j) :=
    (Over.forget _).mapIso (tautologicalFamilyChartPullbackIso K k D)
  have h : tautologicalFamilyFerrersChartInclusion K k D ≫ (π) =
      Spec.algebraMap Coeff Q ≫ (j) := by
    rw [tautologicalFamilyFerrersChartInclusion, Category.assoc, pullback.condition,
      ← Category.assoc, tautologicalFamilyFerrersChart_pullbackSnd]
  exact (IsPullback.of_iso_pullback ⟨h⟩ e rfl
    (tautologicalFamilyFerrersChart_pullbackSnd K k D)).flip

/-- The actual tautological sections over the open Ferrers chart are its coordinate quotient. -/
def tautologicalFamilyChartSectionsEquiv : Γ(Z, (π) ⁻¹ᵁ U) ≃+* Q :=
  (graphChartSectionIso (tautologicalFamilyFerrersChart_isPullback K k D)).commRingCatIsoToRingEquiv

variable [Algebra ℚ K]

local notation "p" => isospectralToHilbert K hn
local notation "jX" => isospectralChartInclusion K hn D
local notation "B" => reducedOrderedChartRing K D

private theorem orderedChartPullback : IsPullback (Spec.algebraMap Coeff B) (jX) (j) (p) := by
  change IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Coeff B))) (jX) (j) (p)
  rw [← reducedOrderedChartToChart_eq]
  exact (isospectralChartInclusion_isPullback K hn D).flip

private theorem tautologicalFamilyFerrersChart_labelSquare (i : OrderedLabel.{u} (k + 1)) :
    Spec.map (CommRingCat.ofHom (reducedOrderedChartLabelMap K D hn i).toRingHom) ≫
      tautologicalFamilyFerrersChartInclusion K k D =
    (jX) ≫ isospectralToTautologicalLabel K k i := by
  rw [tautologicalFamilyFerrersChartInclusion, isospectralChartLabel_comp_familyChartPullbackIso,
    isospectralChartInclusion_comp_toTautologicalLabel]

/-- Pulling back an actual tautological section by a label is the reduced chart evaluation. -/
theorem isospectralLabelPullback_app_chart (i : OrderedLabel.{u} (k + 1))
    (x : Γ(Z, (π) ⁻¹ᵁ U)) :
    isospectralStructureChartSectionsEquiv K hn D
      ((structurePushforwardMapOver (isospectralToTautologicalLabel K k i)
        (isospectralToTautologicalLabel_comp_base K k i)).app U x) =
    reducedOrderedChartLabelMap K D hn i (tautologicalFamilyChartSectionsEquiv K k D x) :=
  graphChartSections_mapOver (tautologicalFamilyFerrersChart_isPullback K k D)
    (orderedChartPullback K k D) (isospectralToTautologicalLabel K k i)
    (isospectralToTautologicalLabel_comp_base K k i) (reducedOrderedChartLabelMap K D hn i).toRingHom
    (tautologicalFamilyFerrersChart_labelSquare K k D i)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

end QtSelection.Geometry.Character
