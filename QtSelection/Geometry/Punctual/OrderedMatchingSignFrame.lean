import QtSelection.Geometry.Punctual.OrderedMatchingSignEigenspace

/-!
# The normalized generator of the matching sign frame
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u


variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m)

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
private abbrev matchingPermutationGroup (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)
local notation "G" => matchingPermutationGroup K n m

local instance matchingFrameInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance matchingFrameInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

omit [Field K] in
private theorem blockSign_sq (g : G) :
    orderedMatchingBlockSign R g * orderedMatchingBlockSign R g = 1 := by
  have hUnit (s : ℤˣ) : ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := by
    have hs := congrArg (fun t : ℤˣ ↦ ((t : ℤ) : R)) (Int.units_mul_self s)
    simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using hs
  rw [orderedMatchingBlockSign, mul_mul_mul_comm, hUnit, hUnit, mul_one]

variable [CharZero K] [Algebra K R]

/-- The tensor determinant pairing identifies the sign eigenspace of the actual
matching quotient and sends the coefficient generator to the normalized determinant tensor. -/
theorem orderedChartMatchingQuotient_exists_framedSignEquiv
    (a : reducedOrderedChartRing K D →ₗ[D₀] D₀)
    (b : reducedOrderedChartRing K E →ₗ[E₀] E₀)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E) :
    let p := SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
    ∃ c : Rˣ, (c : R) = (n.factorial : R) * (m.factorial : R) ∧
      ∃ e : (R ⧸ SignIdeal.projectedIdeal (R := R) («A» := U) p I) ≃ₗ[R]
          orderedChartMatchingQuotientSignSpace K D E L R hn hm,
        (e 1 : U ⧸ I) = (↑c⁻¹ : R) • Ideal.Quotient.mk I
          (orderedChartBaseChangeSignVector K D hn R ⊗ₜ[R] orderedChartBaseChangeSignVector K E hm R) := by
  dsimp only
  obtain ⟨ℓ, c, hc, hℓ, hLine, hOrbit⟩ :=
    orderedChartMatching_exists_normalizedSignFrame_with_orbit K D hn R E hm a b ha hb
  let p : U →ₗ[R] R := SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
  let ρ (g : G) := (orderedChartMatchingRelabel K D E R hn hm g.1 g.2).toLinearMap
  let ρq (g : G) := (orderedChartMatchingQuotientRelabel K D E L R hn hm g).toLinearMap
  let w : G → R := orderedMatchingBlockSign R
  have hNorm : (↑c⁻¹ : R) * (Fintype.card G : R) = 1 := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_ulift,
      Fintype.card_ulift, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, ← hc]
    exact Units.inv_mul c
  have hSt := orderedChartMatchingIdeal_smul_mem_of_weightedOrbit K D E L R hn hm w
    (↑c⁻¹ : R) p ℓ hOrbit
  have hCompat (g : G) (x : U) : ρq g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (ρ g x) :=
    orderedChartMatchingQuotientRelabel_mk K D E L R hn hm g x
  let e := SignIdeal.quotientCharacterEquiv (R := R) («A» := U) p I (ℓ := ℓ) hℓ hSt
    ρ ρq w (↑c⁻¹ : R) hCompat (fun g ↦ hLine g.1 g.2) (blockSign_sq K R) hNorm hOrbit
  let vD := orderedChartBaseChangeSignVector K D hn R
  let vE := orderedChartBaseChangeSignVector K E hm R
  let v : U := vD ⊗ₜ[R] vE
  have hV (g : G) : orderedChartMatchingRelabel K D E R hn hm g.1 g.2 v = w g • v := by
    change (orderedChartFiberRelabel K D R g.1 vD) ⊗ₜ[R]
      (orderedChartFiberRelabel K E R g.2 vE) = _
    rw [orderedChartBaseChangeSignVector_relabel K D hn R,
      orderedChartBaseChangeSignVector_relabel K E hm R]
    exact TensorProduct.smul_tmul_smul (R := R)
      ((Equiv.Perm.sign g.1 : ℤ) : R) ((Equiv.Perm.sign g.2 : ℤ) : R) vD vE
  have hpV : p v = (c : R) := by
    change SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
      (vD ⊗ₜ[R] vE) = (c : R)
    rw [SignIdeal.tensorProjection_tmul, orderedChartBaseChangeAlternate_vandermonde K D hn R a ha,
      orderedChartBaseChangeAlternate_vandermonde K E hm R b hb, hc]
  have hcℓ : (c : R) • ℓ = v := by
    have hv := hOrbit v
    change p v • ℓ = (↑c⁻¹ : R) • ∑ g : G, w g • orderedChartMatchingRelabel K D E R hn hm g.1 g.2 v at hv
    have hterm (g : G) : w g • orderedChartMatchingRelabel K D E R hn hm g.1 g.2 v = v := by
      rw [hV, smul_smul]
      change (orderedMatchingBlockSign R g * orderedMatchingBlockSign R g) • v = v
      rw [blockSign_sq K R, one_smul]
    simp only [hpV, hterm] at hv
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hNorm, one_smul] at hv
    exact hv
  have hFrame : ℓ = (↑c⁻¹ : R) • v := by
    rw [← hcℓ, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine ⟨c, hc, e, ?_⟩
  change SignIdeal.nativeQuotientLine p I ℓ hSt (Ideal.Quotient.mk (SignIdeal.projectedIdeal p I) 1) =
    (↑c⁻¹ : R) • Ideal.Quotient.mk I v
  rw [SignIdeal.nativeQuotientLine_apply_mk, one_smul, hFrame]
  exact map_smul (Ideal.Quotient.mkₐ R I) (↑c⁻¹ : R) v

end QtSelection.Geometry.MonomialChart.Atlas
