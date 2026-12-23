import QtSelection.Geometry.Character.HaimanLabelEvaluationChart
import QtSelection.Geometry.Character.HaimanLabelEvaluationGlobal
import QtSelection.Geometry.Cohomology.AffineSectionsDetectExact

/-!
# The tautological sheaf as the sheaf of label stabilizer invariants

The actual tautological structure direct image identifies with the
stabilizer-invariant subsheaf of the isospectral structure direct image.
The identification is induced by the universal-family map at the label.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (k : ℕ)

local notation "n" => k + 1
local notation "hn" => Nat.succ_pos k
local notation "H" => hilbertScheme K n
local notation "a" => hilbertToBase K n
local notation "Z" => hilbertUniversalFamilyScheme K a (𝟙 (H))
local notation "π" => hilbertUniversalFamilyToBase K a (𝟙 (H))
local notation "X" => isospectralHilbertScheme K hn
local notation "p" => isospectralToHilbert K hn
local notation "P" => isospectralStructureDirectImage K hn
local notation "B" => hilbertTautologicalStructureDirectImage K k
local notation "j" D => ferrersChartInclusion K hn D
local notation "U" D => (j D).opensRange

private abbrev InvariantLabel (_ : Type u) (m : ℕ) := OrderedLabel.{u} m
local notation "L" => InvariantLabel K n
local notation "S" i => isospectralLabelInvariantSheaf K k i
local notation "χ" i => (fun _ : orderedChartLabelStabilizer i ↦ (1 : ℤ))
local notation "ρ" i => isospectralLabelStabilizerAction K k i

private theorem isospectralTautologicalLabelToInvariant_app_bijective
    (D : FerrersIndex.{u} (k + 1)) (i : L) :
    Function.Bijective ((isospectralTautologicalLabelToInvariant K k i).app (U D)) := by
  let f := isospectralTautologicalLabelToInvariant K k i
  let q := schemeModuleSignEigensheafSectionsEquiv (ρ i) (χ i) (U D)
  let ordered := isospectralStructureChartSectionsEquiv K hn D
  let b := tautologicalFamilyChartSectionsEquiv K k D
  let e := reducedOrderedChartLabelEquivStabilizer_charZero K D hn i
  have hval (x : Γ((B), U D)) :
      ordered (q (f.app (U D) x) : Γ((P), U D)) = (e (b x) : reducedOrderedChartRing K D) := by
    have h : (q (f.app (U D) x) : Γ((P), U D)) =
        (isospectralTautologicalLabelPullback K k i).app (U D) x :=
      (schemeModuleSignEigensheafSectionsEquiv_apply_coe (ρ i) (χ i) (U D) (f.app (U D) x)).trans
        (congrArg (fun m : (B) ⟶ (P) ↦ m.app (U D) x)
          (isospectralTautologicalLabelToInvariant_ι K k i))
    exact (congrArg ordered h).trans (isospectralLabelPullback_app_chart K k D i x)
  constructor
  · intro x y h
    apply b.injective
    apply e.injective
    apply Subtype.ext
    exact (hval x).symm.trans ((congrArg (fun z ↦ ordered (q z : Γ((P), U D))) h).trans (hval y))
  · intro y
    have hy (σ : orderedChartLabelStabilizer i) :
        ((ρ i) σ).asHom.app (U D) (q y : Γ((P), U D)) = (q y : Γ((P), U D)) := by
      have h := (mem_schemeModuleSectionSignSpace (ρ i) (χ i) (U D)
        (q y : Γ((P), U D))).mp (q y).property σ
      exact h.trans (one_zsmul _)
    let z : reducedOrderedChartStabilizerSubalgebra K D i :=
      ⟨ordered (q y : Γ((P), U D)), (mem_reducedOrderedChartStabilizerSubalgebra K D i _).mpr (by
        intro σ hσ
        exact (isospectralStructureDirectImageAction_app_chart K hn D σ _).symm.trans
          (congrArg ordered (hy ⟨σ, hσ⟩)))⟩
    refine ⟨b.symm (e.symm z), ?_⟩
    apply q.injective
    apply Subtype.ext
    apply ordered.injective
    rw [hval, RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- Evaluation at the given label is an isomorphism from the tautological sheaf to the
stabilizer invariants, as a morphism of native sheaves on the full Hilbert scheme. -/
theorem isospectralTautologicalLabelToInvariant_isIso (i : L) :
    IsIso (isospectralTautologicalLabelToInvariant K k i) := by
  let _ : IsAffineHom (π) := by
    let plane := Spec.algebraMap K (Plane (R := K))
    let _ : IsAffineHom plane := inferInstance
    let _ : IsAffineHom (pullback.fst a plane) := MorphismProperty.pullback_fst _ _ ‹IsAffineHom plane›
    change IsAffineHom
      ((hilbertUniversalFamilyIdeal K a (𝟙 (H))).subschemeι ≫ pullback.fst a plane)
    infer_instance
  let _ : (P).IsQuasicoherent := by
    let _ := Cohomology.structureUnit_isQuasicoherent (X)
    exact isQuasicoherent_affinePushforward (p) (SheafOfModules.unit (X).ringCatSheaf)
  let _ : (B).IsQuasicoherent := by
    let _ := Cohomology.structureUnit_isQuasicoherent (Z)
    exact isQuasicoherent_affinePushforward (π) (SheafOfModules.unit (Z).ringCatSheaf)
  let _ : (S i).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent (ρ i) (χ i)
  let cover := (glueData K ferrersWords (ferrersWords_hasOne hn)).openCover
  let W (D : FerrersIndex.{u} (k + 1)) : (H).Opens := U D
  have hW (D : FerrersIndex.{u} (k + 1)) : IsAffineOpen (W D) := isAffineOpen_opensRange (j D)
  have hCover (x : H) : ∃ D, x ∈ W D := by
    obtain ⟨D, y, hy⟩ := cover.exists_eq x
    exact ⟨D, Scheme.Hom.mem_opensRange.mpr ⟨y, hy⟩⟩
  let f := isospectralTautologicalLabelToInvariant K k i
  have h (D : FerrersIndex.{u} (k + 1)) : Function.Bijective (f.app (W D)) :=
    isospectralTautologicalLabelToInvariant_app_bijective K k D i
  let _ : Mono f :=
    Cohomology.schemeModule_mono_of_affineCover_sections f W hW hCover (fun D ↦ (h D).1)
  let _ : Epi f :=
    Cohomology.schemeModule_epi_of_affineCover_sections f W hW hCover (fun D ↦ (h D).2)
  exact isIso_of_mono_of_epi f

/-- The tautological sheaf and the native stabilizer-invariant direct image
are canonically isomorphic via evaluation. -/
def hilbertTautologicalLabelInvariantIso (i : L) : (B) ≅ (S i) :=
  letI := isospectralTautologicalLabelToInvariant_isIso K k i
  asIso (isospectralTautologicalLabelToInvariant K k i)

@[reassoc (attr := simp)]
theorem hilbertTautologicalLabelInvariantIso_hom_ι (i : L) :
    (hilbertTautologicalLabelInvariantIso K k i).hom ≫
        schemeModuleSignEigensheafι (ρ i) (χ i) =
      isospectralTautologicalLabelPullback K k i :=
  isospectralTautologicalLabelToInvariant_ι K k i

end QtSelection.Geometry.Character
