import QtSelection.Geometry.Character.OrderedTripleMatchingQuotient

/-!
# Joint label and torus actions on the native matching-quotient Tor
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Koszul

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "C" => orderedChartFiberRing K L R
local notation "U" => A ⊗[R] B
local notation "T" => U ⊗[R] C
local notation "P" => orderedChartMatchingIdeal K D E L R
local notation "c" => isospectralTripleHilbertChart K D E L R hn hm h
local notation "e" => orderedUnionTripleChartEquation K hn hm h (c)
local notation "N" => ModuleCat.of R (U ⧸ P)
local notation "Q" => restrictedQuotient R e
local notation "ρ" => orderedChartMatchingQuotientRepresentation K D E L R hn hm
local notation "τ" => orderedTripleChartScaleEquiv K R a b σ D E L h₁ h₂ h₃
local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
local notation "sQ" => orderedChartMatchingQuotientScaleOver K D E L R a b σ.toRingHom
  (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
local notation "hBase" => orderedTripleChartScaleEquiv_comp_algebraMap K D E L R a b σ h₁ h₂ h₃
local notation "hi" => orderedTripleChartScaleEquiv_equationIdeal_le K D E L R hn hm h a b σ h₁ h₂ h₃
local notation "qScale" => scalarEquationQuotientAutomorphism σ.toRingEquiv (τ) hBase e hi
local notation "perm[" g "]" => orderedTripleChartKoszulPerm g
local notation "phi[" g "]" => (orderedTripleChartRelabel K D E L R hn hm h g).toAlgHom
local notation "he[" g "]" => orderedTripleChartRelabel_finEquations K D E L R hn hm h g
local notation "qLab[" g "]" => restrictedQuotientRelabel R e (phi[g]) (perm[g]) (he[g])
local notation "shape" => ComplexShape.down ℕ
local notation "point" => ModuleCat.of R K
local notation "F[" p "]" => (Tor (ModuleCat R) p).obj (point)
local notation "chain" => scalarTensorComplex R e (point)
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

local instance orderedMatchingPointTorInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedMatchingPointTorInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance orderedMatchingPointTorRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R U C inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance orderedMatchingPointTorAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := U) («B» := C)

private def orderedMatchingQuotientModuleIso : Q ≅ N := by
  let q := orderedTripleMatchingQuotientEquiv K D E L R hn hm h
  let i : Q ≃ₗ[R] N :=
    { q.toAddEquiv with
      map_smul' := fun r x ↦ by
        let V := T ⧸ Ideal.span (Set.range (finEquations e))
        let y : V := x
        change q ((algebraMap R T r) • y) = r • q y
        calc
          _ = q (algebraMap T V (algebraMap R T r) * y) := congrArg q (Algebra.smul_def _ y)
          _ = q (algebraMap R V r) * q y := by rw [← IsScalarTower.algebraMap_apply R T V, map_mul]
          _ = _ := by rw [q.commutes, ← Algebra.smul_def] }
  exact i.toModuleIso

local notation "j" => orderedMatchingQuotientModuleIso K D E L R hn hm h

variable (a b : Kˣ) (σ : R ≃ₐ[K] R)
variable
  (h₁ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords D)) R) =
    (algebraMap (CoordinateRing K (ferrersWords D)) R).comp (chartScale K (ferrersWords D) a b).toRingHom)
  (h₂ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords E)) R) =
    (algebraMap (CoordinateRing K (ferrersWords E)) R).comp (chartScale K (ferrersWords E) a b).toRingHom)
  (h₃ : σ.toRingHom.comp (algebraMap (CoordinateRing K (ferrersWords L)) R) =
    (algebraMap (CoordinateRing K (ferrersWords L)) R).comp (chartScale K (ferrersWords L) a b).toRingHom)

omit [CharZero K] in
/-- Simultaneous scaling is a semilinear endomorphism of the native matching quotient. -/
def orderedChartMatchingQuotientScaleHom : N ⟶ (twist).obj N := by
  let Y := (twist).obj N
  exact @ModuleCat.ofHom R _ N Y (N).isAddCommGroup (N).isModule Y.isAddCommGroup Y.isModule
    { toFun := sQ
      map_add' := map_add sQ
      map_smul' := orderedChartMatchingQuotientScaleOver_smul K D E L R a b σ.toRingHom }

local notation "scale" => orderedChartMatchingQuotientScaleHom K D E L R a b σ h₁ h₂ h₃

omit [CharZero K] in
/-- Scaling on the matching quotient restricts to its genuine sign submodule. -/
theorem orderedChartMatchingQuotientScaleHom_inclusion :
    let W := orderedChartMatchingQuotientSignSpace K D E L R hn hm
    let i := ModuleCat.ofHom (Submodule.subtype W)
    i ≫ scale =
      orderedChartMatchingQuotientSignScale K D E L R a b σ.toRingHom hn hm
        (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) ≫ (twist).map i := by
  rfl

private theorem matchingQuotientIso_relabel (g : OrderedMatchingPerm.{0} n m) :
    ModuleCat.ofHom ((ρ) g) ≫ (j).inv = (j).inv ≫ qLab[g] := by
  apply (cancel_mono (j).hom).mp
  rw [Category.assoc, (j).inv_hom_id, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let q := orderedTripleMatchingQuotientEquiv K D E L R hn hm h
  change orderedChartMatchingQuotientRelabel K D E L R hn hm g x = q (qLab[g] (q.symm x))
  rw [orderedTripleMatchingQuotientEquiv_relabel, AlgEquiv.apply_symm_apply]

private theorem matchingQuotientIso_scale :
    (j).inv ≫ qScale = scale ≫ (twist).map (j).inv := by
  apply (cancel_mono ((twist).map (j).hom)).mp
  rw [Category.assoc scale, ← Functor.map_comp, (j).inv_hom_id, (twist).map_id, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let q := orderedTripleMatchingQuotientEquiv K D E L R hn hm h
  change q (qScale (q.symm x)) = sQ x
  rw [orderedTripleMatchingQuotientEquiv_scale, AlgEquiv.apply_symm_apply]

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)] [IsAlgClosed K] [IsNoetherianRing R] [Nontrivial R]

variable (hOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h))
variable [Algebra R K]

/-- The native point Tor of the matching quotient is the homology of the
ordered coordinate Koszul complex restricted to the point. -/
def torIsoOrderedMatchingQuotientKoszul (p : ℕ) : ((F[p]).obj (N)) ≅ (chain).homology p :=
  (F[p]).mapIso (j).symm ≪≫ torIsoOrderedUnionTripleHilbertChartHomology K D E L R hn hm h hOpen point p

/-- The lift of block relabelling to the derived restriction. -/
abbrev orderedTriplePointKoszulRelabel (g : OrderedMatchingPerm.{0} n m) : (chain) ⟶ (chain) :=
  ((tensorLeft (point)).mapHomologicalComplex shape).map
    (scalarComplexRelabel R e (phi[g]) (perm[g]) (he[g]))

local notation "lab[" g "]" => orderedTriplePointKoszulRelabel K D E L R hn hm h g

theorem torIsoOrderedMatchingQuotientKoszul_relabel (p : ℕ) (g : OrderedMatchingPerm.{0} n m) :
    let i := torIsoOrderedMatchingQuotientKoszul K D E L R hn hm h hOpen p
    (F[p]).map (ModuleCat.ofHom ((ρ) g)) ≫ i.hom =
      i.hom ≫ HomologicalComplex.homologyMap (lab[g]) p := by
  let i := torIsoOrderedUnionTripleHilbertChartHomology K D E L R hn hm h hOpen point p
  change (F[p]).map (ModuleCat.ofHom ((ρ) g)) ≫ (F[p]).map (j).inv ≫ i.hom =
    ((F[p]).map (j).inv ≫ i.hom) ≫ HomologicalComplex.homologyMap (lab[g]) p
  rw [← Category.assoc, ← Functor.map_comp, matchingQuotientIso_relabel, Functor.map_comp,
    Category.assoc, torIsoOrderedUnionTripleHilbertChartHomology_relabel K D E L R hn hm h hOpen point p g,
    Category.assoc]

variable (hPoint : ∀ r, algebraMap R K (σ r) = algebraMap R K r)

/-- The semilinear torus lift on the ordered coordinate Koszul restriction. -/
abbrev orderedTriplePointKoszulScale : (chain) ⟶ (chain) :=
  pointTensorResolutionAction K σ.toRingEquiv hPoint
    (orderedUnionTripleHilbertChartProjectiveResolution K D E L R hn hm h hOpen)
    (scalarComplexAutomorphism σ.toRingEquiv (τ) hBase e
      (orderedTripleChartDiagonalScale K D E L R a b)
      (orderedTripleChartDiagonalScale_covector K D E L R hn hm h a b σ h₁ h₂ h₃))

local notation "torus" => orderedTriplePointKoszulScale K D E L R hn hm h a b σ h₁ h₂ h₃ hOpen hPoint

theorem torIsoOrderedMatchingQuotientKoszul_scale (p : ℕ) :
    let i := torIsoOrderedMatchingQuotientKoszul K D E L R hn hm h hOpen p
    pointTorSemilinearAction K σ.toRingEquiv hPoint (scale) p ≫ i.hom =
      i.hom ≫ HomologicalComplex.homologyMap (torus) p := by
  let i := torIsoOrderedUnionTripleHilbertChartHomology K D E L R hn hm h hOpen point p
  have hNat := pointTorSemilinearAction_naturality K σ.toRingEquiv hPoint
    (scale) (qScale) (j).inv (matchingQuotientIso_scale K D E L R hn hm h a b σ h₁ h₂ h₃) p
  change pointTorSemilinearAction K σ.toRingEquiv hPoint (scale) p ≫ (F[p]).map (j).inv ≫ i.hom =
    ((F[p]).map (j).inv ≫ i.hom) ≫ HomologicalComplex.homologyMap (torus) p
  rw [← Category.assoc, ← hNat, Category.assoc,
    torIsoOrderedUnionTripleHilbertChartHomology_semilinear K D E L R hn hm h a b σ h₁ h₂ h₃ hOpen K hPoint p,
    Category.assoc]

end QtSelection.Geometry.MonomialChart.Atlas
