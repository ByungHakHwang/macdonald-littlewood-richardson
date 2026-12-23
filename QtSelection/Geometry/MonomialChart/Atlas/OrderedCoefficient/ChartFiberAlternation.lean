import QtSelection.Geometry.Punctual.OrderedChartSignFrame

/-!
# Determinant alternation after affine base change
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

universe u

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Reduced" => reducedOrderedChartRing K D
local notation "I" => orderedChartTautologicalIdeal K D
local notation "B" => Plane (R := Chart) ⧸ I
local notation "q" => orderedChartTautologicalQuotientAlgHom K D hn
local notation "b" => orderedChartTautologicalBasis K D

private theorem orderedChartAlternate_relabel (σ : Equiv.Perm (OrderedLabel.{u} n))
    (p : orderedChartLabelledRing K D) :
    orderedChartAlternate K D (orderedChartLabelledRelabel K D σ p) =
      (Equiv.Perm.sign σ : ℤ) • orderedChartAlternate K D p := by
  classical
  let f := (orderedChartAlternate K D).comp (orderedChartLabelledRelabel K D σ).toLinearMap
  let g := (Equiv.Perm.sign σ : ℤ) • orderedChartAlternate K D
  suffices h : f = g from DFunLike.congr_fun h p
  apply labelledPlaneLinear_ext I
  intro a
  have h : orderedChartLabelledRelabel K D σ (labelledPlaneProduct I a) =
      labelledPlaneProduct I (a ∘ σ.symm) := by
    change labelledPlaneRelabel I σ (labelledPlaneProduct I a) = _
    rw [labelledPlaneRelabel_product, labelledPlaneProduct]
    exact Fintype.prod_equiv σ _ _ (by intro i; simp)
  change orderedChartAlternate K D (orderedChartLabelledRelabel K D σ (labelledPlaneProduct I a)) =
    (Equiv.Perm.sign σ : ℤ) • orderedChartAlternate K D (labelledPlaneProduct I a)
  rw [h]
  change labelledPlaneAlternate I b (labelledPlaneProduct I (a ∘ σ.symm)) =
    (Equiv.Perm.sign σ : ℤ) • labelledPlaneAlternate I b (labelledPlaneProduct I a)
  have hσ : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ :=
    inv_eq_of_mul_eq_one_right (Int.units_mul_self _)
  rw [labelledPlaneAlternate_product, labelledPlaneAlternate_product, AlternatingMap.map_perm]
  change Equiv.Perm.sign σ⁻¹ • (b).det a = _
  rw [map_inv, hσ, Units.smul_def]

variable (R : Type u) [CommRing R] [Algebra (CoordinateRing K (ferrersWords D)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "B₀" => R ⊗[Chart] B
local notation "alt" => fun (a : Reduced →ₗ[Chart] Chart) ↦ Module.Dual.baseChange R a

private theorem reducedOrderedChartLabelMapBaseChange_tmul (i : OrderedLabel.{u} n) (r : R) (x : B) :
    reducedOrderedChartLabelMapBaseChange K D R hn i (r ⊗ₜ[Chart] x) =
      r ⊗ₜ[Chart] q (orderedChartLabelledInclusion K D i x) := by
  rw [reducedOrderedChartLabelMapBaseChange, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

/-- A descended determinant functional on the actual ordered chart changes
by the sign when the labels are permuted, over any affine base. -/
theorem orderedChartFiberAlternate_relabel
    (a : Reduced →ₗ[Chart] Chart) (ha : a.comp (q).toLinearMap = orderedChartAlternate K D)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) (x : A) :
    alt a (orderedChartFiberRelabel K D R σ x) = (Equiv.Perm.sign σ : ℤ) • alt a x := by
  have he (z : Reduced) : a (reducedOrderedChartRelabel K D σ z) =
      (Equiv.Perm.sign σ : ℤ) • a z := by
    obtain ⟨p, rfl⟩ := orderedChartTautologicalQuotient_surjective K D hn z
    have hq := DFunLike.congr_fun (orderedChartTautologicalQuotientAlgHom_comp_relabel K D hn σ) p
    change q (orderedChartLabelledRelabel K D σ p) = reducedOrderedChartRelabel K D σ (q p) at hq
    have hap (t : orderedChartLabelledRing K D) : a (q t) = orderedChartAlternate K D t :=
      DFunLike.congr_fun ha t
    change a (reducedOrderedChartRelabel K D σ (q p)) = (Equiv.Perm.sign σ : ℤ) • a (q p)
    rw [← hq, hap, hap, orderedChartAlternate_relabel]
  induction x using TensorProduct.inductionOn with
  | tmul r z =>
    change alt a (Algebra.TensorProduct.map (AlgHom.id R R) (reducedOrderedChartRelabel K D σ)
      (r ⊗ₜ[Chart] z)) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Module.Dual.baseChange_apply_tmul,
      Module.Dual.baseChange_apply_tmul, he]
    simp only [Algebra.smul_def, map_zsmul, mul_assoc]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- The scalar-extended functional computes the determinant of every product
of elements of the tautological quotient, in its scalar-extended Ferrers basis. -/
theorem orderedChartFiberAlternate_product
    (a : Reduced →ₗ[Chart] Chart) (ha : a.comp (q).toLinearMap = orderedChartAlternate K D)
    (x : (OrderedLabel.{u} n) → B₀) :
    alt a (∏ i, reducedOrderedChartLabelMapBaseChange K D R hn i (x i)) = ((b).baseChange R).det x := by
  classical
  let f : MultilinearMap R (fun _ : (OrderedLabel.{u} n) ↦ B₀) R :=
    (alt a).compMultilinearMap ((MultilinearMap.mkPiAlgebra R (OrderedLabel.{u} n) A).compLinearMap
      (fun i ↦ (reducedOrderedChartLabelMapBaseChange K D R hn i).toLinearMap))
  have hf : f = ((b).baseChange R).det.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ : (OrderedLabel.{u} n) ↦ (b).baseChange R)
    intro v
    simp only [f, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
      Module.Basis.baseChange_apply, reducedOrderedChartLabelMapBaseChange_tmul]
    let includeReduced : Reduced →ₐ[Chart] A := Algebra.TensorProduct.includeRight
    change alt a (∏ i, includeReduced (q (orderedChartLabelledInclusion K D i (b (v i))))) = _
    rw [← map_prod includeReduced, ← map_prod q]
    change alt a ((1 : R) ⊗ₜ[Chart] q (∏ i, orderedChartLabelledInclusion K D i (b (v i)))) = _
    rw [Module.Dual.baseChange_apply_tmul]
    have hap : a (q (∏ i, orderedChartLabelledInclusion K D i (b (v i)))) =
        (b).det (b ∘ v) := (DFunLike.congr_fun ha _).trans (orderedChartAlternate_product K D _)
    change (a (q (∏ i, orderedChartLabelledInclusion K D i (b (v i))))) • (1 : R) =
      ((b).baseChange R).det (fun i ↦ (1 : R) ⊗ₜ[Chart] b (v i))
    rw [hap, Algebra.smul_def, mul_one, Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, Algebra.smul_def]
  exact DFunLike.congr_fun hf x

end QtSelection.Geometry.MonomialChart.Atlas
