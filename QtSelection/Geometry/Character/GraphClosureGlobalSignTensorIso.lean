import QtSelection.Geometry.Character.GraphClosureGlobalSignAffineRestriction
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartIdeal
import QtSelection.Geometry.Character.GraphClosureGlobalSignCover
import QtSelection.Geometry.Character.GraphClosureGlobalSignDescent
import QtSelection.Geometry.Character.GraphClosureGlobalSignTensorQuotient
import QtSelection.Geometry.Character.TripleChartMatching
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenSectionsIso
import QtSelection.Geometry.Canonical.SchemeModuleSignEigensheafQuasicoherent

/-!
# The sign summand of the native ordered matching direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

section Frame

variable {S R L M TI TO : Type u} [CommRing S] [CommRing R]
  [AddCommGroup L] [AddCommGroup M] [Module S L] [Module S M]
  [AddCommGroup TI] [AddCommGroup TO] [Module R TI] [Module R TO]
  (scalar : S ≃+* R)

local instance : RingHomInvPair scalar.toRingHom scalar.symm.toRingHom := RingHomInvPair.of_ringEquiv scalar
local instance : RingHomInvPair scalar.symm.toRingHom scalar.toRingHom := RingHomInvPair.of_ringEquiv scalar.symm

private theorem frame_and_kernel_of_semilinear_commuting_quotient (I : Ideal R)
    (si : L ≃ₛₗ[scalar.toRingHom] TI) (so : M ≃ₛₗ[scalar.toRingHom] TO)
    (ei : R ≃ₗ[R] TI) (eo : (R ⧸ I) ≃ₗ[R] TO) (f : L → M)
    (hf : ∀ x, so (f x) = eo (Ideal.Quotient.mk I (ei.symm (si x))))
    (kernelPredicate : S → Prop) (hIdeal : ∀ r, scalar r ∈ I ↔ kernelPredicate r) :
    ∃ frame : S ≃ₗ[S] L, Function.Surjective f ∧ ∀ r, f (frame r) = 0 ↔ kernelPredicate r := by
  let frameMap := LinearMap.toSpanSingleton S L (si.symm (ei 1))
  have hframe (r : S) : si (frameMap r) = ei (scalar r) := by
    change si (r • si.symm (ei 1)) = _
    rw [si.map_smulₛₗ, si.apply_symm_apply, ← ei.map_smul, smul_eq_mul, mul_one]
    rfl
  have hBij : Function.Bijective frameMap := by
    constructor
    · intro r s hrs
      apply scalar.injective
      apply ei.injective
      rw [← hframe, ← hframe, hrs]
    · intro x
      obtain ⟨r, hr⟩ := scalar.surjective (ei.symm (si x))
      exact ⟨r, si.injective (by rw [hframe, hr, ei.apply_symm_apply])⟩
  let frame := LinearEquiv.ofBijective frameMap hBij
  have hEval (r : S) : so (f (frame r)) = eo (Ideal.Quotient.mk I (scalar r)) := by
    rw [hf, show si (frame r) = ei (scalar r) from hframe r, ei.symm_apply_apply]
  refine ⟨frame, ?_, ?_⟩
  · intro y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eo.symm (so y))
    obtain ⟨s, hs⟩ := scalar.surjective r
    exact ⟨frame s, so.injective (by rw [hEval, hs, hr, eo.apply_symm_apply])⟩
  · intro r
    rw [← so.map_eq_zero_iff, hEval, eo.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    exact hIdeal r

end Frame

section Chart

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
  [flatLeft : Flat (isospectralToHilbert K hn)] [flatRight : Flat (isospectralToHilbert K hm)]
  [flatOutput : Flat (isospectralToHilbert K h)]
  [chartOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

local notation "LeftRing" => orderedChartFiberRing K D R
local notation "RightRing" => orderedChartFiberRing K E R
local notation "InputRing" => LeftRing ⊗[R] RightRing
local notation "MatchIdeal" => orderedChartMatchingIdeal K D E L R
local notation "GraphIdeal" => graphClosureChartIdeal K D E L R hn hm h
local notation "chart" => hilbertChartTriple K D E L R hn hm h
local notation "V" => (chart).opensRange
local notation "Ambient" => unionGraphAmbient K hn hm h
local notation "ChartScalar" => Γ(Ambient, V)
local notation "InputSign" => graphOrderedInputSignSheaf K hn hm h
local notation "MatchingSign" => graphOrderedMatchingSignSheaf K hn hm h
local notation "restriction" => graphOrderedSignRestriction K hn hm h
local notation "GraphInclusion" => (globalUnionGraphMap K hn hm h).imageι
local notation "eScalar" => graphAmbientCoefficientEquiv (R := R) (chart)
local instance graphSignTensorChartInputRing : CommRing InputRing :=
  @Algebra.TensorProduct.instCommRing R LeftRing RightRing inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance graphSignTensorChartInputAlgebra : Algebra R InputRing :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := LeftRing) («B» := RightRing)

local instance : RingHomInvPair (eScalar).toRingHom (eScalar).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (eScalar)
local instance : RingHomInvPair (eScalar).symm.toRingHom (eScalar).toRingHom :=
  RingHomInvPair.of_ringEquiv (eScalar).symm

include flatLeft flatRight flatOutput in
/-- The actual input sign sections form a line. In its affine frame the native
restriction is surjective and has kernel the closed graph ideal. -/
theorem graphOrderedSignRestriction_chart_frame_and_kernel_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ frame : ChartScalar ≃ₗ[ChartScalar] Γ(InputSign, V),
      Function.Surjective ((restriction).app V) ∧
      ∀ r : ChartScalar, (restriction).app V (frame r) = 0 ↔
        r ∈ RingHom.ker ((GraphInclusion).app V).hom := by
  let coordinates := graphOrderedSignChartCoordinates K D E L R hn hm h
  let si := coordinates.input
  let so := coordinates.matching
  have hmap := coordinates.restriction_apply_coe
  have hFrames : ∃ ei : R ≃ₗ[R] graphChartInputSignSpace K D E R hn hm,
      ∃ eo : (R ⧸ GraphIdeal) ≃ₗ[R] orderedChartMatchingQuotientSignSpace K D E L R hn hm,
        ∀ r : R, (eo (Ideal.Quotient.mk GraphIdeal r) : InputRing ⧸ MatchIdeal) =
          Ideal.Quotient.mk MatchIdeal (ei r : InputRing) :=
    @graphClosureChart_exists_compatibleSignFrames_of_flat_of_socle
      K _ _ _ n m D E L R _ _ _ _ _ _ _ _ hn hm h flatLeft flatRight flatOutput
      chartOpen hSocle
  obtain ⟨ei, eo, heo⟩ := hFrames
  have hEval (x : Γ(InputSign, V)) : so ((restriction).app V x) =
      eo (Ideal.Quotient.mk GraphIdeal (ei.symm (si x))) := by
    apply Subtype.ext
    rw [hmap, heo, ei.apply_symm_apply]
  let kernelPredicate (r : ChartScalar) := r ∈ RingHom.ker ((GraphInclusion).app V).hom
  have hIdeal (r : ChartScalar) : (eScalar) r ∈ GraphIdeal ↔ kernelPredicate r :=
    graphClosureChartIdeal_mem_iff_global_kernel K D E L R hn hm h chartOpen r
  obtain ⟨frame, hSurj, hKer⟩ := frame_and_kernel_of_semilinear_commuting_quotient
    (S := ChartScalar) (R := R) (eScalar) GraphIdeal si so ei eo ((restriction).app V) hEval
    kernelPredicate hIdeal
  refine ⟨frame, hSurj, ?_⟩
  exact hKer

include flatLeft flatRight flatOutput in
/-- The native input sign sheaf is trivial of rank one on each triple
Ferrers chart. -/
theorem graphOrderedInputSignSheaf_trivial_on_chart_of_flat_of_socle
    (hSocle : punctualOrderedFiberSocleOne K) :
    Nonempty ((InputSign).restrict (V).ι ≅ SheafOfModules.unit (V).toScheme.ringCatSheaf) := by
  let hV := isAffineOpen_opensRange (chart)
  let _ : IsAffineHom (orderedGraphInputsToAmbient K hn hm h) := by
    change IsAffineHom (pullback.snd (isospectralPairToHilbert K hn hm) _)
    infer_instance
  let _ : (graphOrderedInputModule K hn hm h).IsQuasicoherent :=
    schemeClosedStructureModule_isQuasicoherent (orderedGraphInputsToAmbient K hn hm h)
  let _ : (InputSign).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent _ _
  let O := SheafOfModules.unit (Ambient).ringCatSheaf
  let _ : O.IsQuasicoherent := Cohomology.structureUnit_isQuasicoherent (Ambient)
  obtain ⟨frame, _, _⟩ := graphOrderedSignRestriction_chart_frame_and_kernel_of_flat_of_socle K D E L R hn hm h hSocle
  exact ⟨schemeModuleAffineOpenSectionsIso hV (InputSign) O frame.symm.toModuleIso ≪≫
    Scheme.Modules.restrictUnitIso (V).ι⟩

end Chart

section Global

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
  [flatLeft : Flat (isospectralToHilbert K hn)] [flatRight : Flat (isospectralToHilbert K hm)]
  [flatOutput : Flat (isospectralToHilbert K h)]

local notation "Ambient" => unionGraphAmbient K hn hm h
local notation "InputSign" => graphOrderedInputSignSheaf K hn hm h
local notation "MatchingSign" => graphOrderedMatchingSignSheaf K hn hm h
local notation "GraphInclusion" => (globalUnionGraphMap K hn hm h).imageι
local notation "GraphModule" => schemeClosedStructureModule (GraphInclusion)
local notation "TensorTarget" => schemeModuleTensor (GraphModule) (InputSign)
local notation "tensorQuotient" => schemeModuleClosedTensorQuotient (GraphInclusion) (InputSign)

include flatLeft flatRight flatOutput in
/-- Over the full Hilbert ambient, the sign direct image of the ordered matching
scheme is the closed graph structure module tensor the input sign line.
The isomorphism identifies the canonical restrictions from the input sign sheaf. -/
theorem exists_graphOrderedMatchingSignSheafIso_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ e : TensorTarget ≅ MatchingSign,
      (tensorQuotient) ≫ e.hom = graphOrderedSignRestriction K hn hm h := by
  let _ : IsAffineHom (orderedGraphInputsToAmbient K hn hm h) := by
    change IsAffineHom (pullback.snd (isospectralPairToHilbert K hn hm) _)
    infer_instance
  let _ : (graphOrderedInputModule K hn hm h).IsQuasicoherent :=
    schemeClosedStructureModule_isQuasicoherent (orderedGraphInputsToAmbient K hn hm h)
  let _ : (graphOrderedMatchingModule K hn hm h).IsQuasicoherent :=
    schemeClosedStructureModule_isQuasicoherent (orderedUnionTripleToAmbient K hn hm h)
  let _ : (InputSign).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent _ _
  let _ : (MatchingSign).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent _ _
  let _ : (GraphModule).IsQuasicoherent := schemeClosedStructureModule_isQuasicoherent (GraphInclusion)
  let _ : (TensorTarget).IsQuasicoherent := schemeModuleTensor_isQuasicoherent (GraphModule) (InputSign)
  let I := (FerrersIndex.{u} n × FerrersIndex.{u} m) × FerrersIndex.{u} (n + m)
  let U (i : I) : (Ambient).Opens := (chartTripleInclusion K i.1.1 i.1.2 i.2 hn hm h).opensRange
  have hU (i : I) : IsAffineOpen (U i) := isAffineOpen_opensRange _
  have hCover (x : Ambient) : ∃ i, x ∈ U i := exists_mem_chartTripleOpensRange K hn hm h x
  let a := graphOrderedSignRestriction K hn hm h
  let b := tensorQuotient
  have hLocal (i : I) : Function.Surjective (b.app (U i)) ∧ Function.Surjective (a.app (U i)) ∧
      ∀ x : Γ(InputSign, U i), b.app (U i) x = 0 ↔ a.app (U i) x = 0 := by
    let D := i.1.1
    let E := i.1.2
    let L := i.2
    let R := TripleChartRing K D E L
    let _ := tripleChartLeftAlgebra K D E L
    let _ := tripleChartMiddleAlgebra K D E L
    let _ := tripleChartOutputAlgebra K D E L
    let _ := tripleChartLeft_isScalarTower K D E L
    let _ := tripleChartMiddle_isScalarTower K D E L
    let _ := tripleChartOutput_isScalarTower K D E L
    let c := hilbertChartTriple K D E L R hn hm h
    have hc : c = chartTripleInclusion K D E L hn hm h := hilbertChartTriple_eq_chartTripleInclusion K D E L hn hm h
    let hOpen : IsOpenImmersion c := hc.symm ▸ inferInstanceAs (IsOpenImmersion (chartTripleInclusion K D E L hn hm h))
    let _ := hOpen
    have hUV : U i = c.opensRange := by
      apply TopologicalSpace.Opens.ext
      change Set.range (chartTripleInclusion K D E L hn hm h) = Set.range c
      exact congrArg (fun f : Spec (CommRingCat.of R) ⟶ Ambient ↦ Set.range f) hc.symm
    rw [hUV]
    obtain ⟨frame, hSurj, hKer⟩ := graphOrderedSignRestriction_chart_frame_and_kernel_of_flat_of_socle K D E L R hn hm h hSocle
    obtain ⟨hTensorSurj, hTensorKer⟩ := schemeModuleClosedTensorQuotient_app_surjective_kernel
      (GraphInclusion) (InputSign) (isAffineOpen_opensRange c) frame
    refine ⟨hTensorSurj, hSurj, ?_⟩
    intro x
    obtain ⟨r, rfl⟩ := frame.surjective x
    exact (hTensorKer r).trans (hKer r).symm
  exact exists_schemeModuleIso_of_affineCover_equalKernels U hU hCover b a
    (fun i ↦ (hLocal i).1) (fun i ↦ (hLocal i).2.1) (fun i ↦ (hLocal i).2.2)

end Global

end QtSelection.Geometry.Character
