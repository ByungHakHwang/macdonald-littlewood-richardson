import QtSelection.Geometry.Column.AxisSwapAlternation
import QtSelection.Geometry.Punctual.SignAverageStability
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Normalizing the sign frame over an affine coefficient ring
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

universe u


variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n)
variable (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "I" => orderedChartTautologicalIdeal K D
local notation "basis" => orderedChartTautologicalBasis K D
local notation "q" => orderedChartTautologicalQuotientAlgHom K D hn
local notation "δ" => reducedOrderedChartVandermonde K D hn

/-- The descending alternating functional evaluates the Ferrers determinant to the number
of permutations of the labels. -/
theorem reducedOrderedChartAlternate_vandermonde
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (q).toLinearMap = orderedChartAlternate K D) :
    a δ = (n.factorial : Chart) := by
  classical
  change a ((q) (labelledPlaneVandermonde I basis)) = _
  rw [show a ((q) (labelledPlaneVandermonde I basis)) =
      labelledPlaneAlternate I basis (labelledPlaneVandermonde I basis) from
    DFunLike.congr_fun ha (labelledPlaneVandermonde I basis)]
  rw [labelledPlaneVandermonde, Matrix.det_apply, map_sum]
  have hOne (σ : Equiv.Perm (OrderedLabel.{u} n)) :
      labelledPlaneAlternate I basis
        (Equiv.Perm.sign σ • ∏ i, labelledPlaneEvaluationMatrix I basis (σ i) i) = 1 := by
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    have he : (∏ i, labelledPlaneEvaluationMatrix I basis (σ i) i) =
        labelledPlaneProduct I (basis ∘ σ.symm) := by
      unfold labelledPlaneEvaluationMatrix labelledPlaneProduct
      refine Fintype.prod_equiv σ _ _ (fun i ↦ ?_)
      simp only [Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rw [he, labelledPlaneAlternate_product, AlternatingMap.map_perm, Module.Basis.det_self]
    have hσ : Equiv.Perm.sign σ.symm = (Equiv.Perm.sign σ)⁻¹ := map_inv Equiv.Perm.sign σ
    rw [hσ, smul_smul, mul_inv_cancel, one_smul]
  simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_ulift,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

variable (R : Type u) [CommRing R] [Algebra (CoordinateRing K (ferrersWords D)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "ρ" => orderedChartFiberLabelRepresentation K D R hn

/-- The evaluation determinant in the ordered chart with changed coefficients. -/
def orderedChartBaseChangeSignVector : A := (1 : R) ⊗ₜ[Chart] δ

/-- The scalar-extended evaluation determinant transforms by the sign of its permutation. -/
theorem orderedChartBaseChangeSignVector_relabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedChartFiberRelabel K D R σ (orderedChartBaseChangeSignVector K D hn R) =
      ((Equiv.Perm.sign σ : ℤ) : R) • orderedChartBaseChangeSignVector K D hn R := by
  change Algebra.TensorProduct.map (AlgHom.id R R) (reducedOrderedChartRelabel K D σ)
      ((1 : R) ⊗ₜ[Chart] δ) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, reducedOrderedChartRelabel_vandermonde,
    Units.smul_def]
  calc
    _ = (Equiv.Perm.sign σ : ℤ) • orderedChartBaseChangeSignVector K D hn R :=
      map_zsmul (TensorProduct.mk Chart R Reduced 1) _ _
    _ = _ :=
      (Int.cast_smul_eq_zsmul R (Equiv.Perm.sign σ : ℤ)
        (orderedChartBaseChangeSignVector K D hn R)).symm

/-- Signed averaging in the chart with changed coefficients is multiplication by its
evaluation determinant after applying the scalar-extended alternating functional. -/
theorem orderedChartBaseChange_signedOrbit_eq_alternate_smul
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (q).toLinearMap = orderedChartAlternate K D) (x : A) :
    (∑ σ : Equiv.Perm (OrderedLabel.{u} n), Equiv.Perm.sign σ • ρ σ x) =
      Module.Dual.baseChange R a x • orderedChartBaseChangeSignVector K D hn R := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy, add_smul]
  | tmul c y =>
    calc
      _ = c ⊗ₜ[Chart] (∑ σ : Equiv.Perm (OrderedLabel.{u} n),
          Equiv.Perm.sign σ • reducedOrderedChartRelabel K D σ y) := by
        rw [TensorProduct.tmul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        change Equiv.Perm.sign σ • Algebra.TensorProduct.map (AlgHom.id R R)
          (reducedOrderedChartRelabel K D σ) (c ⊗ₜ[Chart] y) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Units.smul_def, Units.smul_def]
        exact (map_zsmul (TensorProduct.mk Chart R Reduced c) _ _).symm
      _ = c ⊗ₜ[Chart] (a y • δ) := by
        rw [reducedOrderedChart_signedOrbit_eq_alternate_smul K D hn a ha]
      _ = (a y • c) ⊗ₜ[Chart] δ := (TensorProduct.smul_tmul (a y) c δ).symm
      _ = _ := by
        rw [Module.Dual.baseChange_apply_tmul, orderedChartBaseChangeSignVector,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Scalar extension keeps the factorial value of the alternating functional
on the chart evaluation determinant. -/
theorem orderedChartBaseChangeAlternate_vandermonde
    (a : Reduced →ₗ[Chart] Chart)
    (ha : a.comp (q).toLinearMap = orderedChartAlternate K D) :
    Module.Dual.baseChange R a (orderedChartBaseChangeSignVector K D hn R) = (n.factorial : R) := by
  rw [orderedChartBaseChangeSignVector, Module.Dual.baseChange_apply_tmul,
    reducedOrderedChartAlternate_vandermonde K D hn a ha, Algebra.smul_def, map_natCast, mul_one]

section Matching

variable [CharZero K] [Algebra K R]
variable {m : ℕ} (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (hm : 0 < m)

local notation "Chart₂" => CoordinateRing K (ferrersWords E)
local notation "Reduced₂" => reducedOrderedChartRing K E
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B

local instance orderedMatchingSignFrameRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- The normalized tensor determinant spans the signed average, and each
independent block permutation acts on it by the product of its two signs. -/
theorem orderedChartMatching_exists_normalizedSignFrame_with_orbit
    (a : Reduced →ₗ[Chart] Chart) (b : Reduced₂ →ₗ[Chart₂] Chart₂)
    (ha : a.comp (q).toLinearMap = orderedChartAlternate K D)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E) :
    ∃ (ℓ : U) (c : Rˣ), (c : R) = (n.factorial : R) * (m.factorial : R) ∧
      SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b) ℓ = 1 ∧
      (∀ (σ : Equiv.Perm (OrderedLabel.{u} n)) (τ : Equiv.Perm (OrderedLabel.{u} m)),
        orderedChartMatchingRelabel K D E R hn hm σ τ ℓ =
          (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) • ℓ) ∧
      ∀ z, SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b) z • ℓ =
        (↑c⁻¹ : R) • ∑ g : Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m),
          (((Equiv.Perm.sign g.1 : ℤ) : R) * ((Equiv.Perm.sign g.2 : ℤ) : R)) •
            orderedChartMatchingRelabel K D E R hn hm g.1 g.2 z := by
  let v₁ := orderedChartBaseChangeSignVector K D hn R
  let v₂ := orderedChartBaseChangeSignVector K E hm R
  let p₁ := Module.Dual.baseChange R a
  let p₂ := Module.Dual.baseChange R b
  let p := SignIdeal.tensorProjection p₁ p₂
  have hFact (k : ℕ) : IsUnit (k.factorial : R) := by
    rw [← map_natCast (algebraMap K R)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).map (algebraMap K R)
  obtain ⟨c, hc⟩ := (hFact n).mul (hFact m)
  let s : R := ↑c⁻¹
  let ℓ : U := s • (v₁ ⊗ₜ[R] v₂)
  refine ⟨ℓ, c, hc, ?_, ?_, ?_⟩
  · change SignIdeal.tensorProjection p₁ p₂ (s • (v₁ ⊗ₜ[R] v₂)) = 1
    rw [map_smul, smul_eq_mul, SignIdeal.tensorProjection_tmul]
    change s * (Module.Dual.baseChange R a (orderedChartBaseChangeSignVector K D hn R) *
      Module.Dual.baseChange R b (orderedChartBaseChangeSignVector K E hm R)) = 1
    rw [orderedChartBaseChangeAlternate_vandermonde K D hn R a ha,
      orderedChartBaseChangeAlternate_vandermonde K E hm R b hb, ← hc]
    exact Units.inv_mul c
  · intro σ τ
    let e := orderedChartMatchingRelabel K D E R hn hm σ τ
    change e.toLinearMap (s • (v₁ ⊗ₜ[R] v₂)) = _
    rw [map_smul]
    change s • (orderedChartFiberRelabel K D R σ v₁ ⊗ₜ[R]
      orderedChartFiberRelabel K E R τ v₂) = _
    rw [orderedChartBaseChangeSignVector_relabel K D hn R σ,
      orderedChartBaseChangeSignVector_relabel K E hm R τ,
      TensorProduct.smul_tmul_smul, smul_comm s]
  · let ρ₁ := orderedChartFiberLabelRepresentation K D R hn
    let ρ₂ := orderedChartFiberLabelRepresentation K E R hm
    let w₁ (g : Equiv.Perm (OrderedLabel.{u} n)) : R := (Equiv.Perm.sign g : ℤ)
    let w₂ (g : Equiv.Perm (OrderedLabel.{u} m)) : R := (Equiv.Perm.sign g : ℤ)
    have h₁ (x : A) : p₁ x • v₁ = (1 : R) • ∑ g, w₁ g • ρ₁ g x := by
      calc
        _ = ∑ g, Equiv.Perm.sign g • ρ₁ g x :=
          (orderedChartBaseChange_signedOrbit_eq_alternate_smul K D hn R a ha x).symm
        _ = _ := by
          rw [one_smul]
          apply Finset.sum_congr rfl
          intro g _
          rw [Units.smul_def]
          exact (Int.cast_smul_eq_zsmul R (Equiv.Perm.sign g : ℤ) (ρ₁ g x)).symm
    have h₂ (x : B) : p₂ x • v₂ = (1 : R) • ∑ g, w₂ g • ρ₂ g x := by
      calc
        _ = ∑ g, Equiv.Perm.sign g • ρ₂ g x :=
          (orderedChartBaseChange_signedOrbit_eq_alternate_smul K E hm R b hb x).symm
        _ = _ := by
          rw [one_smul]
          apply Finset.sum_congr rfl
          intro g _
          rw [Units.smul_def]
          exact (Int.cast_smul_eq_zsmul R (Equiv.Perm.sign g : ℤ) (ρ₂ g x)).symm
    have hAction (g : Equiv.Perm (OrderedLabel.{u} n)) (h : Equiv.Perm (OrderedLabel.{u} m))
        (x : U) :
        TensorProduct.map (ρ₁ g) (ρ₂ h) x = orderedChartMatchingRelabel K D E R hn hm g h x := by
      induction x using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    intro z
    change p z • (s • (v₁ ⊗ₜ[R] v₂)) = _
    rw [smul_comm (p z) s]
    apply congrArg (fun x : U ↦ s • x)
    simpa only [one_mul, one_smul, hAction] using
      SignIdeal.tensorProjection_weightedOrbit ρ₁ ρ₂ w₁ w₂ 1 1 p₁ p₂ v₁ v₂ h₁ h₂ z

/-- The tensor determinant functional admits a normalized sign vector whose
framed sign projection preserves the actual ordered matching ideal. -/
theorem orderedChartMatching_exists_normalizedSignFrame
    (a : Reduced →ₗ[Chart] Chart) (b : Reduced₂ →ₗ[Chart₂] Chart₂)
    (ha : a.comp (q).toLinearMap = orderedChartAlternate K D)
    (hb : b.comp (orderedChartTautologicalQuotientAlgHom K E hm).toLinearMap = orderedChartAlternate K E) :
    ∃ ℓ : U,
      SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b) ℓ = 1 ∧
      ∀ z ∈ orderedChartMatchingIdeal K D E L R,
        SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b) z • ℓ ∈
          orderedChartMatchingIdeal K D E L R := by
  obtain ⟨ℓ, c, _, hℓ, _, hOrbit⟩ :=
    orderedChartMatching_exists_normalizedSignFrame_with_orbit K D hn R E hm a b ha hb
  refine ⟨ℓ, hℓ, ?_⟩
  exact orderedChartMatchingIdeal_smul_mem_of_weightedOrbit K D E L R hn hm
    (fun g ↦ ((Equiv.Perm.sign g.1 : ℤ) : R) * ((Equiv.Perm.sign g.2 : ℤ) : R))
    (↑c⁻¹ : R) _ ℓ hOrbit

end Matching

end QtSelection.Geometry.MonomialChart.Atlas
