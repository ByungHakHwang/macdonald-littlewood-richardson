import QtSelection.Geometry.Punctual.OrderedMatchingStalk
import QtSelection.Geometry.Punctual.OrderedMatchingSignFrame
import QtSelection.Geometry.Punctual.ProjectiveMatchingGraphClosure

/-!
# The determinant generator of the native matching stalk sign line
-/

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character

universe u v w

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "T" => Localization.AtPrime p.asIdeal
local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T
local notation "U₁" => A₁ ⊗[T] B₁
local notation "I₁" => orderedChartMatchingIdeal K D E L T
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "JΓ" => graphClosureChartIdeal K D E L R hn hm h
local notation "Stalk" => orderedMatchingChartPushforwardStalk K D E L R hn hm h p
local notation "eSt" => orderedMatchingChartPushforwardStalkAlgEquiv K D E L R hn hm h p
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (p : PrimeSpectrum R)

local instance matchingStalkFrameLocRing : CommRing U₁ :=
  @Algebra.TensorProduct.instCommRing T A₁ B₁ inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance matchingStalkFrameLocAlgebra : Algebra T U₁ :=
  Algebra.TensorProduct.leftAlgebra (R := T) (S := T) («A» := A₁) («B» := B₁)
local instance matchingStalkFrameStalkAlgebra : Algebra T Stalk :=
  orderedMatchingChartPushforwardStalkAlgebra K D E L R hn hm h p

omit [IsAlgClosed K] in
set_option maxHeartbeats 2800000 in
/-- A tensor alternation presentation of the affine graph ideal gives the
determinant generator of the native matching stalk sign line. -/
theorem graphClosureChartStalk_exists_framedSignEquiv_of_tensorAlternates
    (a : reducedOrderedChartRing K D →ₗ[D₀] D₀) (b : reducedOrderedChartRing K E →ₗ[E₀] E₀)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E)
    (hJ : JΓ = SignIdeal.projectedIdeal (R := R) («A» := U)
      (SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)) I) :
    ∃ u : Tˣ, (u : T) = (n.factorial : T) * (m.factorial : T) ∧
      ∃ e : (T ⧸ (JΓ).map (algebraMap R T)) ≃ₗ[T]
          orderedMatchingChartPushforwardStalkSignSpace K D E L R hn hm h p,
        (e 1 : Stalk) = (↑u⁻¹ : T) • (eSt).symm (Ideal.Quotient.mk I₁
          (orderedChartBaseChangeSignVector K D hn T ⊗ₜ[T] orderedChartBaseChangeSignVector K E hm T)) := by
  let J₁ := SignIdeal.projectedIdeal (R := T) («A» := U₁)
    (SignIdeal.tensorProjection (Module.Dual.baseChange T a) (Module.Dual.baseChange T b)) I₁
  have hJ₁ : (JΓ).map (algebraMap R T) = J₁ :=
    (congrArg (Ideal.map (algebraMap R T)) hJ).trans
      (orderedChartProjectedMatchingIdeal_map_localization_tensorAlternates K D E L R p.asIdeal.primeCompl a b)
  obtain ⟨u, hu, e, he⟩ := orderedChartMatchingQuotient_exists_framedSignEquiv K D E L T hn hm a b ha hb
  let eS := (eSt).symm.toLinearEquiv.ofSubmodules
    (orderedChartMatchingQuotientSignSpace K D E L T hn hm)
    (orderedMatchingChartPushforwardStalkSignSpace K D E L R hn hm h p)
    (Submodule.map_equiv_eq_comap_symm (eSt).symm.toLinearEquiv _)
  let eΓ := Ideal.quotientEquivAlgOfEq T hJ₁
  refine ⟨u, hu, eΓ.toLinearEquiv.trans (e.trans eS), ?_⟩
  change (eSt).symm (e (eΓ 1) : U₁ ⧸ I₁) = _
  rw [map_one, he, map_smul]

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

end QtSelection.Geometry.MonomialChart.Atlas
