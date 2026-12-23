import QtSelection.Geometry.Punctual.OrderedMatchingSignFrame
import QtSelection.Geometry.Punctual.ProjectiveMatchingGraphClosure

/-!
# Compatible sign frames on an affine union graph chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character

set_option quotPrecheck false
set_option hygiene false
local notation "LeftRing" => orderedChartFiberRing K D R
local notation "RightRing" => orderedChartFiberRing K E R
local notation "InputRing" => LeftRing ⊗[R] RightRing
local notation "MatchIdeal" => orderedChartMatchingIdeal K D E L R
local notation "GraphIdeal" => graphClosureChartIdeal K D E L R hn hm h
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

private abbrev GraphChartPerm (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)
local notation "Perms" => GraphChartPerm K n m

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing
  QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputAlgebra

omit [Field K] in
private theorem graphChartBlockSign_sq (g : Perms) :
    orderedMatchingBlockSign R g * orderedMatchingBlockSign R g = 1 := by
  have hUnit (s : ℤˣ) : ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := by
    have hs := congrArg (fun t : ℤˣ ↦ ((t : ℤ) : R)) (Int.units_mul_self s)
    simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using hs
  rw [orderedMatchingBlockSign, mul_mul_mul_comm, hUnit, hUnit, mul_one]

/-- The simultaneous block-sign submodule of the actual tensor input ring. -/
abbrev graphChartInputSignSpace := SignIdeal.commonCharacterEigenspace
  (fun g : Perms ↦ (orderedChartMatchingRelabel K D E R hn hm g.1 g.2).toLinearMap)
  (orderedMatchingBlockSign R)

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

/-- One normalized alternating tensor frames both sign spaces. Under these frames,
restriction of functions is precisely the coefficient-ring graph quotient. -/
theorem graphClosureChart_exists_compatibleSignFrames_of_flat_of_socle
    (cOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h))
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ eIn : R ≃ₗ[R] graphChartInputSignSpace K D E R hn hm,
      ∃ eOut : (R ⧸ GraphIdeal) ≃ₗ[R] orderedChartMatchingQuotientSignSpace K D E L R hn hm,
        ∀ r : R, (eOut (Ideal.Quotient.mk GraphIdeal r) : InputRing ⧸ MatchIdeal) =
          Ideal.Quotient.mk MatchIdeal (eIn r : InputRing) := by
  obtain ⟨a, b, ha, hb, hGraph⟩ := graphClosureChartIdeal_exists_tensorAlternation_of_flat_of_socle
    K D E L R hn hm h cOpen hSocle
  obtain ⟨ℓ, c, hc, hℓ, hLine, hOrbit⟩ :=
    orderedChartMatching_exists_normalizedSignFrame_with_orbit K D hn R E hm a b ha hb
  let p : InputRing →ₗ[R] R :=
    SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
  let ρ (g : Perms) := (orderedChartMatchingRelabel K D E R hn hm g.1 g.2).toLinearMap
  have hpℓ : p ℓ = 1 := hℓ
  let ρq (g : Perms) := (orderedChartMatchingQuotientRelabel K D E L R hn hm g).toLinearMap
  let w : Perms → R := orderedMatchingBlockSign R
  have hSquare (g : Perms) : w g * w g = 1 := graphChartBlockSign_sq K R g
  have hNorm : (↑c⁻¹ : R) * (Fintype.card Perms : R) = 1 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_ulift,
      Fintype.card_ulift, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, ← hc]
    exact Units.inv_mul c
  have hSt := orderedChartMatchingIdeal_smul_mem_of_weightedOrbit K D E L R hn hm w
    (↑c⁻¹ : R) p ℓ hOrbit
  have hCompat (g : Perms) (x : InputRing) :
      ρq g (Ideal.Quotient.mk MatchIdeal x) = Ideal.Quotient.mk MatchIdeal (ρ g x) :=
    orderedChartMatchingQuotientRelabel_mk K D E L R hn hm g x
  let e := SignIdeal.quotientCharacterEquiv p MatchIdeal (ℓ := ℓ) hℓ hSt
    ρ ρq w (↑c⁻¹ : R) hCompat (fun g ↦ hLine g.1 g.2) hSquare hNorm hOrbit
  let ℓIn : graphChartInputSignSpace K D E R hn hm :=
    ⟨ℓ, (SignIdeal.mem_commonCharacterEigenspace ρ w ℓ).mpr (fun g ↦ hLine g.1 g.2)⟩
  let f := LinearMap.toSpanSingleton R (graphChartInputSignSpace K D E R hn hm) ℓIn
  have hf (r : R) : (f r : InputRing) = r • ℓ := rfl
  have hfInj : Function.Injective f := by
    intro r s hEq
    have hp := congrArg (fun y : graphChartInputSignSpace K D E R hn hm ↦ p y.val) hEq
    change p (r • ℓ) = p (s • ℓ) at hp
    simpa only [map_smul, hpℓ, smul_eq_mul, mul_one] using hp
  have hfSurj : Function.Surjective f := by
    intro y
    refine ⟨p y.val, Subtype.ext ?_⟩
    rw [hf]
    have hy := (SignIdeal.mem_commonCharacterEigenspace ρ w y.val).mp y.property
    have hyOrbit : p y.val • ℓ = (↑c⁻¹ : R) • ∑ g : Perms, w g • ρ g y.val := hOrbit y.val
    simp_rw [hy, smul_smul, hSquare, one_smul] at hyOrbit
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hNorm, one_smul] at hyOrbit
    exact hyOrbit
  let eIn := LinearEquiv.ofBijective f ⟨hfInj, hfSurj⟩
  let eΓ := Ideal.quotientEquivAlgOfEq R hGraph
  refine ⟨eIn, eΓ.toLinearEquiv.trans e, fun r ↦ ?_⟩
  change SignIdeal.nativeQuotientLine p MatchIdeal ℓ hSt
      (Ideal.Quotient.mk (SignIdeal.projectedIdeal p MatchIdeal) r) =
    Ideal.Quotient.mk MatchIdeal (r • ℓ)
  exact rfl

end QtSelection.Geometry.MonomialChart.Atlas
