import QtSelection.Geometry.Character.ScalarKoszulExact
import QtSelection.Geometry.Punctual.OrderedChartScalarRetraction
import QtSelection.Geometry.Punctual.OrderedTripleFlatRegularity
import QtSelection.Geometry.Punctual.OrderedTripleHilbertChart

/-!
# The coordinate Koszul resolution over the actual Hilbert product chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Koszul

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h
local notation "a" => orderedUnionTripleChartEquation K hn hm h (c)
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance orderedTripleKoszulInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleKoszulInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleKoszulRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleKoszulAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

variable [flatLeft : Flat (isospectralToHilbert K hn)] [flatRight : Flat (isospectralToHilbert K hm)]
variable [flatOutput : Flat (isospectralToHilbert K h)]

include hn hm h flatLeft flatRight flatOutput in
/-- The actual ordered triple coefficient algebra is projective over any
Noetherian base of the three Hilbert charts under Haiman flatness. -/
theorem orderedTripleHilbertChart_projective [IsNoetherianRing R] : Module.Projective R T := by
  let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let : Module.Finite R B := orderedChartFiberRing_finite K E R hm
  let : Module.Finite R C := orderedChartFiberRing_finite K L R h
  let : Module.Finite R T := inferInstance
  have hFlatTriple := isospectralTripleToAmbient_flat K hn hm h
  have hFlat : Flat (Spec.algebraMap R T) :=
    MorphismProperty.of_isPullback (P := @Flat)
      (isospectralTripleHilbertChart_isPullback K D E L R hn hm h).flip hFlatTriple
  rw [Spec.algebraMap, Flat.SpecMap_iff] at hFlat
  let : Module.Flat R T := RingHom.flat_algebraMap_iff.mp hFlat
  let : Module.FinitePresentation R T := Module.finitePresentation_of_finite R T
  exact Module.Flat.projective_of_finitePresentation

variable [IsAlgClosed K] [IsNoetherianRing R]
variable [Nontrivial R]

set_option maxHeartbeats 1500000 in
/-- Under Haiman flatness the actual ordered coordinate Koszul complex
resolves the matching quotient as a module over the Hilbert chart. -/
def orderedUnionTripleHilbertChartProjectiveResolution
    (hOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)) :
    ProjectiveResolution (restrictedQuotient R a) := by
  let : Nontrivial T := by
    obtain ⟨p, hp⟩ := exists_orderedChartFiberLinearMap_one K D R hn
    obtain ⟨q, hq⟩ := exists_orderedChartFiberLinearMap_one K E R hm
    obtain ⟨r, hr⟩ := exists_orderedChartFiberLinearMap_one K L R h
    let u : U →ₗ[R] R := (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map p q)
    have hu : u 1 = 1 := by
      change TensorProduct.lid R R (p 1 ⊗ₜ[R] q 1) = 1
      simp [hp, hq]
    let t : T →ₗ[R] R := (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map u r)
    have ht : t 1 = 1 := by
      change TensorProduct.lid R R (u 1 ⊗ₜ[R] r 1) = 1
      simp [hu, hr]
    refine ⟨⟨0, 1, fun he ↦ zero_ne_one (show (0 : R) = 1 from ?_)⟩⟩
    simpa only [map_zero, ht] using congrArg t he
  let : IsOpenImmersion c := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isospectralTripleHilbertChart_isPullback K D E L R hn hm h) hOpen
  let : Module.Projective R T := orderedTripleHilbertChart_projective K D E L R hn hm h
  exact scalarProjectiveResolutionOfExactAtSucc R a
    (orderedUnionTripleChartEquation_koszul_exactAt_succ_of_flat_projections K hn hm h c)

/-- The actual ordered coordinate differences compute Tor of the matching
module with any coefficient module over the Hilbert chart. -/
def torIsoOrderedUnionTripleHilbertChartHomology
    (hOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h))
    (M : ModuleCat.{u} R) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj M).obj (restrictedQuotient R a) ≅
      (scalarTensorComplex R a M).homology p := by
  let P := orderedUnionTripleHilbertChartProjectiveResolution K D E L R hn hm h hOpen
  have hP : P.complex = scalarComplex R a := rfl
  change ((tensorLeft M).leftDerived p).obj (restrictedQuotient R a) ≅
    (((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ)).obj (scalarComplex R a)).homology p
  rw [← hP]
  exact P.isoLeftDerivedObj (tensorLeft M) p

end QtSelection.Geometry.MonomialChart.Atlas
