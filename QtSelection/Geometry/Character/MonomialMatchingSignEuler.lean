import QtSelection.Geometry.Character.MonomialMatchingPointData
import QtSelection.Geometry.Character.OrderedMatchingPointEuler
import QtSelection.Geometry.Character.OrderedMatchingAffineWeightedFrame
import QtSelection.Geometry.Character.ActualGraphWeightedEuler
import QtSelection.Geometry.Character.GraphMatchingChartSpec
import QtSelection.Geometry.Character.PointTorSupport

/-!
# The affine Euler trace of the actual monomial matching sign module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Replication MonomialChart.Atlas MonomialChart.Representable Koszul

set_option quotPrecheck false

set_option hygiene false
local notation "X" => monomialFerrersIndexOfCard D hD
local notation "Y" => monomialFerrersIndexOfCard E hE
local notation "Z" => monomialFerrersIndexOfCard L hL
local notation "R" => TripleChartRing K X Y Z
local notation "CL" => CoordinateRing K (ferrersWords X)
local notation "CM" => CoordinateRing K (ferrersWords Y)
local notation "CN" => CoordinateRing K (ferrersWords Z)
local notation "h" => Nat.add_pos_left hn m
local notation "σ" => tripleChartScale K X Y Z a b
local notation "compat₁" => tripleChartScale_algebraMap_left K X Y Z a b
local notation "compat₂" => tripleChartScale_algebraMap_middle K X Y Z a b
local notation "compat₃" => tripleChartScale_algebraMap_output K X Y Z a b
local notation "hPoint" => monomialTripleChartPoint_eval_scale K a b D E L hD hE hL
local notation "scale" => orderedChartMatchingQuotientSignScale K X Y Z R a b (σ).toRingHom hn hm
  (h₁ := compat₁) (h₂ := compat₂) (h₃ := compat₃)
local notation "lab[" g "]" => orderedTriplePointKoszulRelabel K X Y Z R hn hm h g
local notation "shape" => ComplexShape.down ℕ
local notation "res" => ModuleCat.restrictScalars (algebraMap R K)
local notation "e" => monomialOrderedTripleFiberEquations K D E L hD hE hL
local notation "C" => scalarComplex K e
local notation "j" => monomialOrderedTripleChartTensorComplexIso K D E L hD hE hL hn hm
local notation "G" => OrderedMatchingPerm.{0} n m
local notation "P" => orderedChartMatchingIdeal K X Y Z R
local notation "W" => orderedChartMatchingQuotientSignSpace K X Y Z R hn hm
local notation "family" => (fun t : Role ↦ match t with
  | .left => D
  | .right => E
  | .output => L)
local notation "sizes" => (And.intro hD (And.intro hE hL))
local notation "I" => graphClosureChartIdeal K X Y Z R hn hm h
local notation "Γ" => globalUnionGraphClosure K hn hm h
local notation "ι" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
set_option hygiene true

variable (K : Type) [Field K] [CharZero K] {n m : ℕ}
variable (D E L : YoungDiagram) (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m)

variable (hn : 0 < n) (hm : 0 < m)

local instance monomialEulerHilbertInputRing : CommRing (CL ⊗[K] CM) :=
  @Algebra.TensorProduct.instCommRing K CL CM inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialEulerHilbertInputAlgebra : Algebra K (CL ⊗[K] CM) :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL) («B» := CM)
local instance monomialEulerHilbertChartRing : CommRing R :=
  @Algebra.TensorProduct.instCommRing K (CL ⊗[K] CM) CN
    inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialEulerHilbertChartAlgebra : Algebra K R :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL ⊗[K] CM) («B» := CN)

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

local instance monomialEulerPointAlgebra : Algebra R K := monomialTripleChartPointAlgebra K D E L hD hE hL
local instance monomialEulerPointTower : IsScalarTower K R K :=
  monomialTripleChartPoint_isScalarTower K D E L hD hE hL
local instance monomialEulerChartNontrivial : Nontrivial R := monomialTripleChartRing_nontrivial K D E L hD hE hL
local instance monomialEulerChartNoetherian : IsNoetherianRing R := tripleChartRing_isNoetherian K X Y Z

variable (a b : Kˣ)

/-- The Euler trace on the original sign module at the named affine monomial point. -/
def monomialMatchingSignEulerTrace (r : ℕ) : K :=
  pointTorSemilinearEulerTrace K R (σ).toRingEquiv hPoint scale r

omit [CharZero K] in
theorem monomialMatchingSignChartOpen : IsOpenImmersion (hilbertChartTriple K X Y Z R hn hm h) := by
  rw [hilbertChartTriple_eq_chartTripleInclusion]
  infer_instance

variable [IsAlgClosed K]
variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]

local notation "hOpen" => monomialMatchingSignChartOpen K D E L hD hE hL hn hm
local notation "torus" => orderedTriplePointKoszulScale K X Y Z R hn hm h a b σ compat₁ compat₂ compat₃ hOpen hPoint
attribute [local instance] monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

/-- The named monomial chart sign Euler trace is computed by the terms of
the specialised Koszul complex with the transported geometric action. -/
theorem monomialMatchingSignEulerTrace_eq_termAverage
    (ψ : G → ((C) ⟶ (C)))
    (hψ : ∀ g, (lab[g] ≫ torus) ≫ (j).hom = (j).hom ≫ ((res).mapHomologicalComplex shape).map (ψ g)) :
    monomialMatchingSignEulerTrace K D E L hD hE hL hn hm a b (2 * (n + m)) =
      ∑ p ∈ Finset.range (2 * (n + m) + 1), (-1 : K) ^ p * ∑ g : G,
        ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g) *
          LinearMap.trace K ((C).X p) ((ψ g).f p).hom := by
  let hD' : 0 < D.card := by omega
  let hE' : 0 < E.card := by omega
  let hL' : 0 < L.card := by omega
  let : Module.Finite K (monomialIsospectralFiberRing K D) := monomialIsospectralFiberRing_finite K D hD'
  let : Module.Finite K (monomialIsospectralFiberRing K E) := monomialIsospectralFiberRing_finite K E hE'
  let : Module.Finite K (monomialIsospectralFiberRing K L) := monomialIsospectralFiberRing_finite K L hL'
  let : ∀ p, FiniteDimensional K ((C).X p) := fun p ↦ finite_scalarComplex_term _ K e p
  exact orderedMatchingSignTor_eulerTrace_eq_termAverage K X Y Z R hn hm h a b σ compat₁ compat₂ compat₃ hOpen hPoint
    (j) ψ hψ (2 * (n + m)) (scalarComplex_top_d _ K e)

local notation "A" => orderedChartFiberRing K X R
local notation "B" => orderedChartFiberRing K Y R
local notation "U" => A ⊗[R] B

local instance monomialEulerInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance monomialEulerInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra («R» := R) (S := R) («A» := A) («B» := B)

set_option maxHeartbeats 2500000 in
/-- The monomial sign Euler trace stabilises by the number of ordered
coordinate differences in the affine chart resolution. -/
theorem monomialMatchingSignEulerTrace_stable (r : ℕ) (hr : 2 * (n + m) ≤ r) :
    monomialMatchingSignEulerTrace K D E L hD hE hL hn hm a b r =
      monomialMatchingSignEulerTrace K D E L hD hE hL hn hm a b (2 * (n + m)) := by
  apply pointTorSemilinearEulerTrace_eq_of_vanishingAbove K R (σ).toRingEquiv hPoint scale hr
  intro p hp
  let F := (Tor (ModuleCat R) p).obj (ModuleCat.of R K)
  let M := ModuleCat.of R (U ⧸ P)
  let i := torIsoOrderedMatchingQuotientKoszul K X Y Z R hn hm h hOpen p
  let j' := ((ModuleCat.restrictScalars (algebraMap K R)).mapIso i ≪≫
    pointComplexHomologyIso R K (j) p).toLinearEquiv
  let : Subsingleton ((C).homology p) := ModuleCat.subsingleton_of_isZero
    (isZero_scalarComplex_homology_of_lt _ K e hp)
  let : Subsingleton (F.obj M) := ⟨fun x y ↦ j'.injective (Subsingleton.elim _ _)⟩
  have hCard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let : Invertible (Fintype.card G : K) := invertibleOfNonzero hCard
  let : Invertible (Fintype.card G : R) := by
    rw [← map_natCast (algebraMap K R)]
    exact Invertible.map (algebraMap K R) _
  let i' := torOrderedChartMatchingSignEquiv K X Y Z R hn hm (ModuleCat.of R K) p
  let : Subsingleton (F.obj (ModuleCat.of R W)) := ⟨fun x y ↦
    i'.injective (Subtype.ext (Subsingleton.elim _ _))⟩
  exact ModuleCat.isZero_of_subsingleton _

local notation "x" => (monomialTripleChartPoint K (family) (sizes)).toRingHom

set_option maxHeartbeats 2500000 in
/-- A nonzero actual matching sign Euler trace forces the named rational
monomial point to lift to the graph closure. -/
theorem exists_graphMonomialPointLift_of_matchingSignEulerTrace_ne_zero
    (hSocle : punctualOrderedFiberSocleOne K) (r : ℕ)
    (hTrace : monomialMatchingSignEulerTrace K D E L hD hE hL hn hm a b r ≠ 0) :
    ∃ z : Spec (CommRingCat.of K) ⟶ Γ, z ≫ ι = globalGraphMonomialPoint K (family) hn hm sizes := by
  obtain ⟨i, _⟩ := graphClosureChart_exists_weightedSignFrame_of_flat_of_socle K X Y Z R hn hm h
    hOpen hSocle a b (σ).toRingHom compat₁ compat₂ compat₃
  have hI : I ≤ RingHom.ker x := by
    by_contra hNo
    apply hTrace
    unfold monomialMatchingSignEulerTrace pointTorSemilinearEulerTrace
    simp only
    apply Finset.sum_eq_zero
    intro d _
    let F := (Tor (ModuleCat R) d).obj (ModuleCat.of R K)
    have hz := isZero_pointTor_quotient_of_not_le_ker R K x I hNo d
    have hz' : CategoryTheory.Limits.IsZero (F.obj (ModuleCat.of R
        (orderedChartMatchingQuotientSignSpace K X Y Z R hn hm))) := hz.of_iso (F.mapIso i)
    have ha : pointTorSemilinearAction K (σ).toRingEquiv hPoint scale d = 0 := hz'.eq_of_src _ _
    simp only [ha, Functor.map_zero, ModuleCat.hom_zero, map_zero, mul_zero]
  have hx (s : R) (hs : s ∈ I) : x s = 0 := RingHom.mem_ker.mp (hI hs)
  let f := Ideal.Quotient.lift I x hx
  let z := Spec.map (CommRingCat.ofHom f) ≫ graphClosureChartToGraph K X Y Z R hn hm h
  refine ⟨z, ?_⟩
  rw [Category.assoc, graphClosureChartToGraph_comp, ← Category.assoc, ← Spec.map_comp]
  have hf : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ CommRingCat.ofHom f = CommRingCat.ofHom x :=
    CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk I x hx)
  rw [hf, hilbertChartTriple_eq_chartTripleInclusion]
  exact monomialTripleChartPoint_factor K (family) sizes hn hm

end QtSelection.Geometry.Character
