import QtSelection.Geometry.Character.OrderedTripleChartKoszul
import QtSelection.Geometry.Character.OrderedTripleChartScaleEquiv

/-!
# Semilinear torus on the derived restriction of the actual ordered chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable Koszul

set_option quotPrecheck false

set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h
local notation "e" => orderedUnionTripleChartEquation K hn hm h (c)
local notation "τ" => orderedTripleChartScaleEquiv K R a b σ D E L h₁ h₂ h₃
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

local instance orderedTripleKoszulScaleInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleKoszulScaleInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleKoszulScaleRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleKoszulScaleAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

private abbrev tripleLiftedIndex (_ : Type u) (d : ℕ) := KoszulFin.{u} (2 * d)
private abbrev tripleCoordinateEnumeration (_ : Type u) (d : ℕ) := orderedLabelCoordinateEquivFin.{u} d
local notation "ι" => tripleLiftedIndex K (n + m)
local notation "ξ" => tripleCoordinateEnumeration K (n + m)

variable (a b : Kˣ) (σ : R ≃ₐ[K] R)
variable
  (h₁ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
  (h₂ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
  (h₃ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom)

local notation "w[" i "]" => CycleForm.pencilWeights (algebraMap K R (a : K))
  (algebraMap K R (b : K)) (Prod.snd ((ξ).symm (ULift.down i)))

/-- The ordered coordinate matrix is diagonal with the two plane weights. -/
def orderedTripleChartDiagonalScale : (ι → T) →ₗ[T] (ι → T) :=
  LinearMap.pi fun i ↦ (algebraMap R T (w[i])) • LinearMap.proj i

local notation "f" => orderedTripleChartDiagonalScale K D E L R a b

omit [CharZero K] in
theorem orderedTripleChartScaleEquiv_comp_algebraMap :
    (τ).toRingHom.comp (algebraMap R T) = (algebraMap R T).comp σ.toRingHom :=
  RingHom.ext (orderedTripleChartScaleOver_algebraMap K D E L R a b σ.toRingHom h₁ h₂ h₃)

theorem orderedTripleChartDiagonalScale_covector :
    (coordinateCovector (finEquations e)).comp (f) =
      coordinateCovector (finEquations (τ ∘ e)) := by
  classical
  apply (Pi.basisFun T ι).ext
  intro i
  have hBasis : f (Pi.basisFun T ι i) = algebraMap R T (w[i]) • Pi.basisFun T ι i := by
    ext j
    by_cases hj : j = i
    · subst j
      rfl
    · simp only [orderedTripleChartDiagonalScale, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne hj, smul_zero]
  rw [LinearMap.comp_apply, hBasis, map_smul, coordinateCovector_apply_basis, coordinateCovector_apply_basis]
  change (algebraMap R T (w[i])) • e i.down = τ (e i.down)
  rw [smul_eq_mul, ← Algebra.smul_def (w[i]) (e i.down)]
  exact (orderedTripleChartScaleOver_equation K D E L R a b σ.toRingHom h₁ h₂ h₃ hn hm h i.down).symm

theorem orderedTripleChartScaleEquiv_equationIdeal_le :
    Ideal.span (Set.range (finEquations ((τ) ∘ e))) ≤ Ideal.span (Set.range (finEquations e)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change τ (e i.down) ∈ Ideal.span (Set.range (finEquations e))
  have he := orderedTripleChartScaleOver_equation K D E L R a b σ.toRingHom h₁ h₂ h₃ hn hm h i.down
  change τ (e i.down) = w[i] • e i.down at he
  rw [he, Algebra.smul_def]
  exact (Ideal.span (Set.range (finEquations e))).mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)] [IsAlgClosed K] [IsNoetherianRing R] [Nontrivial R]

/-- A geometric torus fixing the coefficient point acts on derived ordered
restriction through the actual signed-weighted coordinate Koszul complex. -/
theorem torIsoOrderedUnionTripleHilbertChartHomology_semilinear
    (hOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h))
    (k : Type u) [CommRing k] [Algebra R k]
    (hPoint : ∀ r, algebraMap R k (σ r) = algebraMap R k r) (p : ℕ) :
    let hBase := orderedTripleChartScaleEquiv_comp_algebraMap K D E L R a b σ h₁ h₂ h₃
    let hf := orderedTripleChartDiagonalScale_covector K D E L R hn hm h a b σ h₁ h₂ h₃
    let hi := orderedTripleChartScaleEquiv_equationIdeal_le K D E L R hn hm h a b σ h₁ h₂ h₃
    let P := orderedUnionTripleHilbertChartProjectiveResolution K D E L R hn hm h hOpen
    let Q := scalarEquationQuotientAutomorphism σ.toRingEquiv (τ) hBase e hi
    let φ := scalarComplexAutomorphism σ.toRingEquiv (τ) hBase e (f) hf
    let i := torIsoOrderedUnionTripleHilbertChartHomology K D E L R hn hm h hOpen (ModuleCat.of R k) p
    pointTorSemilinearAction k σ.toRingEquiv hPoint Q p ≫ i.hom =
      i.hom ≫ HomologicalComplex.homologyMap (pointTensorResolutionAction k σ.toRingEquiv hPoint P φ) p := by
  let hBase := orderedTripleChartScaleEquiv_comp_algebraMap K D E L R a b σ h₁ h₂ h₃
  let hf := orderedTripleChartDiagonalScale_covector K D E L R hn hm h a b σ h₁ h₂ h₃
  let hi := orderedTripleChartScaleEquiv_equationIdeal_le K D E L R hn hm h a b σ h₁ h₂ h₃
  let P := orderedUnionTripleHilbertChartProjectiveResolution K D E L R hn hm h hOpen
  exact pointTorSemilinearAction_eq_homologyMap k σ.toRingEquiv hPoint P
    (scalarEquationQuotientAutomorphism σ.toRingEquiv (τ) hBase e hi)
    (scalarComplexAutomorphism σ.toRingEquiv (τ) hBase e (f) hf)
    (scalarComplexAutomorphism_augmentation σ.toRingEquiv (τ) hBase e (f) hf hi) p

end QtSelection.Geometry.MonomialChart.Atlas
