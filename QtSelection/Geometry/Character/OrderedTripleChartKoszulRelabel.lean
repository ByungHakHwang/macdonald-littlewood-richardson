import QtSelection.Geometry.Character.KoszulLabelAction
import QtSelection.Geometry.Character.OrderedTripleChartKoszul
import QtSelection.Geometry.Punctual.OrderedTripleChartRelabel

/-!
# Equivariance of the actual ordered chart Tor computation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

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
local notation "G" => OrderedMatchingPerm n m
local notation "ρ[" g "]" => orderedTripleChartRelabel K D E L R hn hm h g
set_option hygiene true

variable (K : Type) [Field K] [CharZero K] {n m : ℕ}
variable (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m) (L : FerrersIndex.{0} (n + m))
variable (R : Type) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance orderedTripleKoszulRelabelInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleKoszulRelabelInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedTripleKoszulRelabelRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedTripleKoszulRelabelAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

/-- Block relabelling on the coordinate indices of the actual Koszul complex. -/
def orderedTripleChartKoszulPerm (g : G) : Equiv.Perm (KoszulFin.{0} (2 * (n + m))) :=
  Equiv.permCongr Equiv.ulift.symm (orderedTripleEquationPerm g)

local notation "perm[" g "]" => orderedTripleChartKoszulPerm g

theorem orderedTripleChartRelabel_finEquations (g : G) (i : KoszulFin.{0} (2 * (n + m))) :
    ρ[g] (finEquations a i) = finEquations a (perm[g] i) :=
  orderedTripleChartRelabel_equation K D E L R hn hm h g i.down

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)] [IsAlgClosed K] [IsNoetherianRing R]
variable [Nontrivial R]

/-- The derived restriction of the actual ordered chart quotient carries
the block action induced by the coordinate Koszul chain maps. -/
theorem torIsoOrderedUnionTripleHilbertChartHomology_relabel
    (hOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h))
    (M : ModuleCat R) (p : ℕ) (g : G) :
    let φ := (ρ[g]).toAlgHom
    let he := orderedTripleChartRelabel_finEquations K D E L R hn hm h g
    let i := torIsoOrderedUnionTripleHilbertChartHomology K D E L R hn hm h hOpen M p
    ((Tor (ModuleCat R) p).obj M).map (restrictedQuotientRelabel R a φ (perm[g]) he) ≫ i.hom =
      i.hom ≫ HomologicalComplex.homologyMap
        ((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ) |>.map
          (scalarComplexRelabel R a φ (perm[g]) he)) p := by
  let φ := (ρ[g]).toAlgHom
  let he := orderedTripleChartRelabel_finEquations K D E L R hn hm h g
  let P := orderedUnionTripleHilbertChartProjectiveResolution K D E L R hn hm h hOpen
  exact ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (restrictedQuotientRelabel R a φ (perm[g]) he)
    P P (scalarComplexRelabel R a φ (perm[g]) he)
    (scalarComplexRelabel_augmentation R a φ (perm[g]) he) (tensorLeft M) p

end QtSelection.Geometry.MonomialChart.Atlas
