import QtSelection.Geometry.Character.OrderedLabelAllocation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberRelabel
import QtSelection.Geometry.Punctual.ChartBaseMatching
import QtSelection.Geometry.Punctual.TensorSignPairing

/-!
# Stability of ordered matching under the signed average
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.SignIdeal

variable {R A G : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype G]

/-- An ideal stable under the orbit maps is stable under their weighted average. -/
theorem smul_mem_of_weightedOrbit (I : Ideal A) (ρ : G → A → A) (w : G → R) (c : R)
    (p : A →ₗ[R] R) (ℓ : A)
    (hIdeal : ∀ g a, a ∈ I → ρ g a ∈ I)
    (hOrbit : ∀ a, p a • ℓ = c • ∑ g, w g • ρ g a) :
    ∀ a ∈ I, p a • ℓ ∈ I := by
  intro a ha
  rw [hOrbit, Algebra.smul_def]
  apply I.mul_mem_left
  apply I.sum_mem
  intro g _
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ (hIdeal g a ha)

/-- The orbit expression for a tensor product of two framed projections is
the average over the independent pairs of orbit maps. -/
theorem tensorProjection_weightedOrbit {B H : Type*} [CommRing B] [Algebra R B] [Fintype H]
    (ρ : G → A →ₗ[R] A) (τ : H → B →ₗ[R] B)
    (w : G → R) (v : H → R) (c d : R) (p : A →ₗ[R] R) (q : B →ₗ[R] R)
    (ℓ : A) (k : B)
    (hp : ∀ a, p a • ℓ = c • ∑ g, w g • ρ g a)
    (hq : ∀ b, q b • k = d • ∑ h, v h • τ h b) (x : A ⊗[R] B) :
    tensorProjection p q x • (ℓ ⊗ₜ[R] k) =
      (c * d) • ∑ gh : G × H, (w gh.1 * v gh.2) • TensorProduct.map (ρ gh.1) (τ gh.2) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, hx, hy]
  | tmul a b =>
    simp only [tensorProjection_tmul, TensorProduct.map_tmul]
    rw [← TensorProduct.smul_tmul_smul, hp, hq, TensorProduct.smul_tmul_smul, Fintype.sum_prod_type]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
    rw [Finset.sum_comm]

end QtSelection.Geometry.SignIdeal

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable MvPolynomial

universe u


variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]

local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
private abbrev matchingOrderedLabel (_ : Type u) (d : ℕ) := OrderedLabel.{u} d
local notation "P" => MvPolynomial (matchingOrderedLabel K (n + m) × Bool) R
private abbrev matchingLabels (_ : Type u) (n m : ℕ) :=
  orderedLabelConsecutiveEquiv.{u} n m

local notation "labels" => matchingLabels K n m

local instance matchingSignInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- The ordered input algebra action of independent block permutations. -/
def orderedChartMatchingRelabel (hn : 0 < n) (hm : 0 < m)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) (τ : Equiv.Perm (OrderedLabel.{u} m)) : U ≃ₐ[R] U :=
  Algebra.TensorProduct.congr (orderedChartFiberRelabelEquiv K D R hn σ)
    (orderedChartFiberRelabelEquiv K E R hm τ)

variable (hn : 0 < n) (hm : 0 < m)
variable (σ : Equiv.Perm (OrderedLabel.{u} n)) (τ : Equiv.Perm (OrderedLabel.{u} m))

local notation "block" => Equiv.permCongr (labels) (Equiv.Perm.sumCongr σ τ)
local notation "polyRelabel" => renameEquiv R (Equiv.prodCongr (block) (Equiv.refl Bool))
local notation "input" => orderedChartInputEval K D E R
local notation "output" => orderedChartFiberEval K L R
local notation "inputRelabel" => orderedChartMatchingRelabel K D E R hn hm σ τ

/-- Evaluation in the ordered product of inputs is compatible with
permuting their two label blocks. -/
theorem orderedChartInputEval_comp_blockRelabel :
    (input).comp (polyRelabel).toAlgHom = (inputRelabel).toAlgHom.comp (input) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  obtain ⟨j, rfl⟩ := (labels).surjective i
  cases j with
  | inl j =>
    have h : block (labels (Sum.inl j)) = labels (Sum.inl (σ j)) := by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, renameEquiv_apply, rename_X,
      Equiv.prodCongr_apply]
    change input (X (block (labels (Sum.inl j)), b)) = _
    rw [h]
    cases b <;> simp [matchingLabels, orderedChartInputEval, orderedPointEval,
      orderedChartMatchingRelabel, Algebra.TensorProduct.includeLeft_apply,
      orderedChartFiberRelabelEquiv]
  | inr j =>
    have h : block (labels (Sum.inr j)) = labels (Sum.inr (τ j)) := by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, renameEquiv_apply, rename_X,
      Equiv.prodCongr_apply]
    change input (X (block (labels (Sum.inr j)), b)) = _
    rw [h]
    cases b <;> simp [matchingLabels, orderedChartInputEval, orderedPointEval,
      orderedChartMatchingRelabel, Algebra.TensorProduct.includeRight_apply,
      orderedChartFiberRelabelEquiv]

private theorem matchingRelabel_outputKernel (h : 0 < n + m) :
    (RingHom.ker (output).toRingHom).map (polyRelabel).toRingHom =
      RingHom.ker (output).toRingHom := by
  have hComm := orderedChartFiberEval_comp_relabel K L R (block)
  have hMem (z : P) : polyRelabel z ∈ RingHom.ker (output).toRingHom ↔
      z ∈ RingHom.ker (output).toRingHom := by
    change output (polyRelabel z) = 0 ↔ output z = 0
    have hz : output (polyRelabel z) = orderedChartFiberRelabel K L R (block) (output z) :=
      DFunLike.congr_fun hComm z
    rw [hz]
    have hInj := (orderedChartFiberRelabelEquiv K L R h (block)).injective
    exact (map_eq_zero_iff _ hInj)
  ext z
  obtain ⟨x, rfl⟩ := (polyRelabel).surjective z
  constructor
  · intro hz
    obtain ⟨y, hy, hxy⟩ := Ideal.mem_image_of_mem_map_of_surjective (polyRelabel).toRingHom
      (polyRelabel).surjective hz
    change polyRelabel y = polyRelabel x at hxy
    exact (hMem x).2 ((polyRelabel).injective hxy ▸ hy)
  · intro hz
    exact Ideal.mem_map_of_mem (polyRelabel).toRingHom ((hMem x).1 hz)

/-- The actual ordered matching ideal is invariant under the two input block permutations. -/
theorem orderedChartMatchingIdeal_map_relabel :
    (orderedChartMatchingIdeal K D E L R).map (inputRelabel).toRingHom =
      orderedChartMatchingIdeal K D E L R := by
  unfold orderedChartMatchingIdeal
  calc
    _ = ((RingHom.ker (output).toRingHom).map (polyRelabel).toRingHom).map (input).toRingHom := by
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      exact congrArg AlgHom.toRingHom (orderedChartInputEval_comp_blockRelabel K D E R hn hm σ τ).symm
    _ = _ := by rw [matchingRelabel_outputKernel K L R σ τ (Nat.add_pos_left hn m)]

/-- The ideal of ordered matching remains stable under any framed sign
projection expressed as a weighted average of the two block actions. -/
theorem orderedChartMatchingIdeal_smul_mem_of_weightedOrbit
    (w : Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m) → R)
    (c : R) (p : U →ₗ[R] R) (ℓ : U)
    (hOrbit : ∀ a, p a • ℓ = c • ∑ g, w g • orderedChartMatchingRelabel K D E R hn hm g.1 g.2 a) :
    ∀ a ∈ orderedChartMatchingIdeal K D E L R, p a • ℓ ∈ orderedChartMatchingIdeal K D E L R := by
  apply SignIdeal.smul_mem_of_weightedOrbit _ _ w c p ℓ _ hOrbit
  rintro ⟨σ, τ⟩ a ha
  let e := orderedChartMatchingRelabel K D E R hn hm σ τ
  have h := Ideal.mem_map_of_mem e.toRingHom ha
  rw [orderedChartMatchingIdeal_map_relabel K D E L R hn hm σ τ] at h
  exact h

end QtSelection.Geometry.MonomialChart.Atlas
