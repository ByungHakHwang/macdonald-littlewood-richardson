import QtSelection.Geometry.Character.GraphClosureGlobalSignFrames

/-!
# The input sign frame from the two ordered determinants
-/

noncomputable section

open AlgebraicGeometry
open QtSelection.Geometry.Column
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "T" => A ⊗[R] B
local notation "InputSign" => graphChartInputSignSpace K D E R hn hm
local notation "vD" => orderedChartBaseChangeSignVector K D hn R
local notation "vE" => orderedChartBaseChangeSignVector K E hm R
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  (hn : 0 < n) (hm : 0 < m)
  [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]

private abbrev BlockPerms (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)

local notation "G" => BlockPerms K n m

local instance productInputRing : CommRing T :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

local instance productInputAlgebra : Algebra R T :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

/-- The ordinary tensor of the two ordered Vandermondes freely generates
the simultaneous input sign space. -/
theorem exists_graphChartInputVandermondeFrame_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ e : R ≃ₗ[R] InputSign, (e 1 : T) = vD ⊗ₜ[R] vE := by
  obtain ⟨a, ⟨ha, _⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_flat_of_socle
    K D hn hSocle R
  obtain ⟨b, ⟨hb, _⟩, _⟩ := reducedOrderedChart_existsUnique_perfect_alternate_baseChange_of_flat_of_socle
    K E hm hSocle R
  obtain ⟨ℓ, c, hc, _, _, hOrbit⟩ :=
    orderedChartMatching_exists_normalizedSignFrame_with_orbit K D hn R E hm a b ha hb
  let p : T →ₗ[R] R := SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
  let ρ (g : G) := (orderedChartMatchingRelabel K D E R hn hm g.1 g.2).toLinearMap
  let w : G → R := orderedMatchingBlockSign R
  let v : T := vD ⊗ₜ[R] vE
  have hV (g : G) : ρ g v = w g • v := by
    change (orderedChartFiberRelabel K D R g.1 vD) ⊗ₜ[R]
      (orderedChartFiberRelabel K E R g.2 vE) = w g • (vD ⊗ₜ[R] vE)
    rw [orderedChartBaseChangeSignVector_relabel K D hn R, orderedChartBaseChangeSignVector_relabel K E hm R]
    exact TensorProduct.smul_tmul_smul (R := R)
      ((Equiv.Perm.sign g.1 : ℤ) : R) ((Equiv.Perm.sign g.2 : ℤ) : R) vD vE
  have hpV : p v = (c : R) := by
    change SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
      (vD ⊗ₜ[R] vE) = (c : R)
    rw [SignIdeal.tensorProjection_tmul, orderedChartBaseChangeAlternate_vandermonde K D hn R a ha,
      orderedChartBaseChangeAlternate_vandermonde K E hm R b hb, hc]
  have hSquare (g : G) : w g * w g = 1 := by
    have hUnit (s : ℤˣ) : ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := by
      have hs := congrArg (fun t : ℤˣ ↦ ((t : ℤ) : R)) (Int.units_mul_self s)
      simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using hs
    change orderedMatchingBlockSign R g * orderedMatchingBlockSign R g = 1
    rw [orderedMatchingBlockSign, mul_mul_mul_comm, hUnit, hUnit, mul_one]
  have hNorm : (↑c⁻¹ : R) * (Fintype.card G : R) = 1 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_ulift,
      Fintype.card_ulift, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, ← hc]
    exact Units.inv_mul c
  have hNormalize (x : T) (hx : ∀ g, ρ g x = w g • x) : p x • ℓ = x := by
    have h := hOrbit x
    change p x • ℓ = (↑c⁻¹ : R) • ∑ g : G, w g • ρ g x at h
    simp_rw [hx, smul_smul, hSquare, one_smul] at h
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hNorm, one_smul] at h
    exact h
  have hcℓ : (c : R) • ℓ = v := (congrArg (· • ℓ) hpV.symm).trans (hNormalize v hV)
  let vSign : InputSign := ⟨v, (SignIdeal.mem_commonCharacterEigenspace ρ w v).mpr hV⟩
  let f := LinearMap.toSpanSingleton R InputSign vSign
  have hBij : Function.Bijective f := by
    constructor
    · intro r s hEq
      have hp := congrArg (fun y : InputSign ↦ p y.val) hEq
      change p (r • v) = p (s • v) at hp
      apply c.isUnit.mul_right_cancel
      simpa only [map_smul, hpV, smul_eq_mul] using hp
    · intro y
      refine ⟨p y.val * (↑c⁻¹ : R), Subtype.ext ?_⟩
      change (p y.val * (↑c⁻¹ : R)) • v = y.val
      rw [← hcℓ, smul_smul, mul_assoc, Units.inv_mul c, mul_one]
      exact hNormalize y.val ((SignIdeal.mem_commonCharacterEigenspace ρ w y.val).mp y.property)
  refine ⟨LinearEquiv.ofBijective f hBij, ?_⟩
  change (1 : R) • v = v
  exact one_smul R v

end QtSelection.Geometry.Character
