import QtSelection.Geometry.Character.GraphClosureEmptyInputChartIdeal
import QtSelection.Geometry.Character.GraphClosureEmptyInputChartSigns
import QtSelection.Geometry.Character.GraphClosureGlobalSignAffineRestriction
import QtSelection.Geometry.Character.GraphClosureGlobalSignDescent
import QtSelection.Geometry.Character.GraphClosureGlobalSignTensorQuotient
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenSectionsIso
import QtSelection.Geometry.Canonical.SchemeModuleSignEigensheafQuasicoherent

/-!
# The native sign direct image for a graph with one nonempty input

The graph is the diagonal in the surviving Hilbert pair. The canonical
restriction of the input sign line to the diagonal identifies with the sign
direct image of the actual ordered self-matching scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 1024
set_option quotPrecheck false

section Frames

variable {S R L M In Out : Type u} [CommRing S] [CommRing R]
  [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
  [AddCommGroup In] [Module R In] [AddCommGroup Out] [Module R Out]
  (scalar : S ≃+* R)

local instance : RingHomInvPair scalar.toRingHom scalar.symm.toRingHom := RingHomInvPair.of_ringEquiv scalar
local instance : RingHomInvPair scalar.symm.toRingHom scalar.toRingHom := RingHomInvPair.of_ringEquiv_symm scalar

private theorem singleFrameAndKernel_of_semilinear (J : Ideal R)
    (si : L ≃ₛₗ[scalar.toRingHom] In) (so : M ≃ₛₗ[scalar.toRingHom] Out)
    (ei : R ≃ₗ[R] In) (eo : (R ⧸ J) ≃ₗ[R] Out) (f : L → M)
    (hf : ∀ x, so (f x) = eo (Ideal.Quotient.mk J (ei.symm (si x))))
    (P : S → Prop) (hP : ∀ r : S, scalar r ∈ J ↔ P r) :
    ∃ frame : S ≃ₗ[S] L, Function.Surjective f ∧ ∀ r : S, f (frame r) = 0 ↔ P r := by
  let frame : S ≃ₗ[S] L :=
    { toAddEquiv := (scalar.toAddEquiv.trans ei.toAddEquiv).trans si.symm.toAddEquiv
      map_smul' := fun r s ↦ by
        apply si.injective
        change si (si.symm (ei (scalar (r * s)))) = si (r • si.symm (ei (scalar s)))
        rw [si.apply_symm_apply, si.map_smulₛₗ, si.apply_symm_apply, map_mul]
        exact ei.map_smul (scalar r) (scalar s) }
  have hFrame (r : S) : si (frame r) = ei (scalar r) := si.apply_symm_apply _
  have hEval (r : S) : so (f (frame r)) = eo (Ideal.Quotient.mk J (scalar r)) := by
    rw [hf, hFrame, ei.symm_apply_apply]
  refine ⟨frame, ?_, ?_⟩
  · intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eo.symm (so y))
    obtain ⟨r, hr⟩ := scalar.surjective a
    exact ⟨frame r, so.injective (by rw [hEval, hr, ha, eo.apply_symm_apply])⟩
  · intro r
    rw [← so.map_eq_zero_iff, hEval, eo.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    exact hP r

end Frames

section Chart

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
  {n : ℕ} (D L : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) [flat : Flat (isospectralToHilbert K hn)]
  [cOpen : IsOpenImmersion (emptyInputHilbertChart K D L R hn)]

local notation "c" => emptyInputHilbertChart K D L R hn
local notation "V" => (c).opensRange
local notation "B" => emptyInputGraphAmbient K hn
local notation "S" => Γ(B, V)
local notation "In" => emptyInputOrderedInputSignSheaf K hn
local notation "Out" => emptyInputOrderedMatchingSignSheaf K hn
local notation "restrictSign" => emptyInputOrderedSignRestriction K hn
local notation "Δ" => emptyInputGraphDiagonal K hn
local notation "A" => orderedChartFiberRing K D R
local notation "I" => singleOrderedChartMatchingIdeal K D L R
local notation "hI" => singleOrderedChartMatchingIdeal_map_relabel K D L R hn

include flat in
set_option maxHeartbeats 1450000 in
/-- In a native affine frame the sign restriction is surjective, with
kernel the coefficient ideal of the actual diagonal immersion. -/
theorem emptyInputSignRestriction_chart_frame_and_kernel_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ frame : S ≃ₗ[S] Γ(In, V), Function.Surjective ((restrictSign).app V) ∧
      ∀ r : S, (restrictSign).app V (frame r) = 0 ↔ r ∈ RingHom.ker ((Δ).app V).hom := by
  let scalar := graphAmbientCoefficientEquiv (c)
  let _ : RingHomInvPair scalar.toRingHom scalar.symm.toRingHom := RingHomInvPair.of_ringEquiv scalar
  let _ : RingHomInvPair scalar.symm.toRingHom scalar.toRingHom := RingHomInvPair.of_ringEquiv_symm scalar
  let si := emptyInputChartInputSignEquiv K D L R hn
  let so := emptyInputChartMatchingSignEquiv K D L R hn
  let f := (restrictSign).app V
  obtain ⟨p, hp, ei, eo, hComp⟩ := emptyInputChart_exists_compatibleSignFrames_of_flat_of_socle K D R hn I hI hSocle
  let _ : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let _ : Module.Projective R A := orderedChartFiberRing_projective_of_flat_of_socle K D R hn
  let J := SignIdeal.projectedIdeal p I
  have hEval (x : Γ(In, V)) : so (f x) = eo (Ideal.Quotient.mk J (ei.symm (si x))) := by
    apply Subtype.ext
    change (emptyInputChartMatchingSignEquiv K D L R hn ((restrictSign).app V x) : A ⧸ I) =
      (eo (Ideal.Quotient.mk J (ei.symm (si x))) : A ⧸ I)
    rw [emptyInputChartSignRestriction_quotient, hComp, ei.apply_symm_apply]
  have hIdeal (r : S) : scalar r ∈ J ↔ r ∈ RingHom.ker ((Δ).app V).hom := by
    change scalar r ∈ SignIdeal.projectedIdeal p I ↔ _
    rw [singleOrderedChartProjectedMatchingIdeal_eq_containment K D L R hn hp]
    exact emptyInputGraphDiagonal_chart_containment_mem_iff_kernel K D L R hn cOpen r
  exact singleFrameAndKernel_of_semilinear scalar J si so ei eo f hEval _ hIdeal

include flat in
/-- The surviving input sign sheaf is trivial on the affine Ferrers chart. -/
theorem emptyInputOrderedInputSignSheaf_trivial_on_chart_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    Nonempty ((In).restrict (V).ι ≅ SheafOfModules.unit (V).toScheme.ringCatSheaf) := by
  let _ : (emptyInputOrderedInputModule K hn).IsQuasicoherent :=
    schemeClosedStructureModule_isQuasicoherent (emptyInputOrderedInputsToAmbient K hn)
  let _ : (In).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent _ _
  let O := SheafOfModules.unit (B).ringCatSheaf
  let _ : O.IsQuasicoherent := Cohomology.structureUnit_isQuasicoherent (B)
  obtain ⟨frame, _, _⟩ := emptyInputSignRestriction_chart_frame_and_kernel_of_flat_of_socle K D L R hn hSocle
  exact ⟨schemeModuleAffineOpenSectionsIso (isAffineOpen_opensRange c) (In) O frame.symm.toModuleIso ≪≫
    Scheme.Modules.restrictUnitIso (V).ι⟩

end Chart

section Global

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
  {n : ℕ} (hn : 0 < n) [flat : Flat (isospectralToHilbert K hn)]

local notation "B" => emptyInputGraphAmbient K hn
local notation "In" => emptyInputOrderedInputSignSheaf K hn
local notation "Out" => emptyInputOrderedMatchingSignSheaf K hn
local notation "signRestriction" => emptyInputOrderedSignRestriction K hn
local notation "Δ" => emptyInputGraphDiagonal K hn
local notation "TensorTarget" => schemeModuleTensor (schemeClosedStructureModule (Δ)) (In)
local notation "tensorQuotient" => schemeModuleClosedTensorQuotient (Δ) (In)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

include flat in
set_option maxHeartbeats 1500000 in
/-- For the actual ordered self-matching after removal of an empty input,
the sign direct image is the diagonal structure module tensored with the
surviving input sign line. The isomorphism respects restriction. -/
theorem exists_emptyInputOrderedMatchingSignSheafIso_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ e : TensorTarget ≅ Out, (tensorQuotient) ≫ e.hom = signRestriction := by
  let _ : (emptyInputOrderedInputModule K hn).IsQuasicoherent :=
    schemeClosedStructureModule_isQuasicoherent (emptyInputOrderedInputsToAmbient K hn)
  let _ : (emptyInputOrderedMatchingModule K hn).IsQuasicoherent :=
    schemeClosedStructureModule_isQuasicoherent (emptyInputOrderedMatchingToAmbient K hn)
  let _ : (In).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent _ _
  let _ : (Out).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent _ _
  let _ : (schemeClosedStructureModule (Δ)).IsQuasicoherent := schemeClosedStructureModule_isQuasicoherent (Δ)
  let _ : (TensorTarget).IsQuasicoherent := schemeModuleTensor_isQuasicoherent (schemeClosedStructureModule (Δ)) (In)
  let Index := FerrersIndex.{u} n × FerrersIndex.{u} n
  let U (i : Index) : (B).Opens := by
    let _ : IsOpenImmersion (chartPairInclusion K i.1 i.2 hn hn) := (chartPairOpenCover K hn hn).map_prop (i.1, i.2)
    exact (chartPairInclusion K i.1 i.2 hn hn).opensRange
  have hU (i : Index) : IsAffineOpen (U i) := by
    let _ : IsOpenImmersion (chartPairInclusion K i.1 i.2 hn hn) := (chartPairOpenCover K hn hn).map_prop (i.1, i.2)
    exact isAffineOpen_opensRange (chartPairInclusion K i.1 i.2 hn hn)
  have hCover (x : B) : ∃ i, x ∈ U i := exists_mem_emptyInputGraphAmbientChartRange K hn x
  let a := signRestriction
  let b := tensorQuotient
  have hLocal (i : Index) : Function.Surjective (b.app (U i)) ∧ Function.Surjective (a.app (U i)) ∧
      ∀ x : Γ(In, U i), b.app (U i) x = 0 ↔ a.app (U i) x = 0 := by
    let D := i.1
    let L := i.2
    let R := PairRing K D L
    let c := emptyInputHilbertChart K D L R hn
    have hc : c = chartPairInclusion K D L hn hn := emptyInputHilbertChart_eq_chartPairInclusion K D L hn
    let _ : IsOpenImmersion (chartPairInclusion K D L hn hn) := (chartPairOpenCover K hn hn).map_prop (D, L)
    let _ : IsOpenImmersion c := hc.symm ▸ inferInstanceAs (IsOpenImmersion (chartPairInclusion K D L hn hn))
    have hUV : U i = c.opensRange := by
      apply TopologicalSpace.Opens.ext
      change Set.range (chartPairInclusion K D L hn hn) = Set.range c
      exact congrArg (fun g : Spec (CommRingCat.of R) ⟶ B ↦ Set.range g) hc.symm
    rw [hUV]
    obtain ⟨frame, hfSurj, hfKer⟩ := emptyInputSignRestriction_chart_frame_and_kernel_of_flat_of_socle K D L R hn hSocle
    obtain ⟨hTensorSurj, hTensorKer⟩ := schemeModuleClosedTensorQuotient_app_surjective_kernel
      (Δ) (In) (isAffineOpen_opensRange c) frame
    refine ⟨hTensorSurj, hfSurj, ?_⟩
    intro x
    obtain ⟨r, rfl⟩ := frame.surjective x
    exact (hTensorKer r).trans (hfKer r).symm
  exact exists_schemeModuleIso_of_affineCover_equalKernels U hU hCover b a
    (fun i ↦ (hLocal i).1) (fun i ↦ (hLocal i).2.1) (fun i ↦ (hLocal i).2.2)

end Global

end QtSelection.Geometry.Character
