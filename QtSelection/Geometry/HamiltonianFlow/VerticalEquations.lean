import Mathlib.Analysis.Complex.Basic
import QtSelection.Geometry.HamiltonianFlow.HomogeneousConormalLift

/-!
# Vertical characters and homogeneous lifts of conormal equations
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open TraceBridge

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable (τ : ℂˣ → A ≃ₐ[ℂ] A)

/-- A regular element on which vertical scaling acts by one integer power. -/
def HasVerticalWeight (d : ℤ) (a : A) : Prop := ∀ t : ℂˣ, τ t a = (t : ℂ) ^ d • a

/-- The subspace spanned by homogeneous elements of arbitrary weight. -/
def verticalWeightSpan : Submodule ℂ A := Submodule.span ℂ {a | ∃ d, HasVerticalWeight τ d a}

theorem mem_verticalWeightSpan_of_weight {d : ℤ} {a : A} (ha : HasVerticalWeight τ d a) :
    a ∈ verticalWeightSpan τ := Submodule.subset_span ⟨d, ha⟩

theorem algebraMap_mem_verticalWeightSpan (c : ℂ) : algebraMap ℂ A c ∈ verticalWeightSpan τ := by
  apply mem_verticalWeightSpan_of_weight τ (d := 0)
  intro t
  simp [AlgEquiv.commutes]

theorem mul_mem_verticalWeightSpan {a b : A} (ha : a ∈ verticalWeightSpan τ)
    (hb : b ∈ verticalWeightSpan τ) : a * b ∈ verticalWeightSpan τ := by
  have hle : verticalWeightSpan τ * verticalWeightSpan τ ≤ verticalWeightSpan τ := by
    rw [verticalWeightSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ⟨p, hp⟩, b, ⟨q, hq⟩, rfl⟩
    refine mem_verticalWeightSpan_of_weight τ (d := p + q) fun t ↦ ?_
    rw [map_mul, hp t, hq t, smul_mul_smul_comm, zpow_add₀ t.ne_zero]
  exact hle (Submodule.mul_mem_mul ha hb)

/-- In the homogeneous span, every vector admits a finite decomposition
whose terms each have an integer vertical weight. -/
theorem exists_verticalWeight_decomposition {a : A} (ha : a ∈ verticalWeightSpan τ) :
    ∃ (s : Finset A) (p : s → A) (w : s → ℤ), a = ∑ i, p i ∧ ∀ i, HasVerticalWeight τ (w i) (p i) := by
  classical
  obtain ⟨c, s, hs, _, hc⟩ := Submodule.mem_span_iff_exists_finset_subset.mp ha
  choose w hw using fun i : s ↦ hs i.property
  refine ⟨s, fun i ↦ c i • i.val, w, ?_, fun i t ↦ ?_⟩
  · exact hc.symm.trans (Finset.sum_coe_sort s (fun a ↦ c a • a)).symm
  · rw [map_smul, hw i t, smul_comm]

/-- The action on tangent derivations at a fixed point. -/
def fixedPointDerivationAction (e : A →ₐ[ℂ] ℂ) (σ : A ≃ₐ[ℂ] A)
    (he : e.comp σ.toAlgHom = e) : PointDerivation e →ₗ[ℂ] PointDerivation e := by
  let : Algebra A ℂ := e.toAlgebra
  let : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  refine
    { toFun := fun D ↦ by
        refine Derivation.mk' (D.toLinearMap.comp σ.toLinearMap) fun a b ↦ ?_
        change D (σ (a * b)) = e a * D (σ b) + e b * D (σ a)
        rw [map_mul, D.leibniz]
        change e (σ a) * D (σ b) + e (σ b) * D (σ a) = _
        rw [show e (σ a) = e a from AlgHom.congr_fun he a,
          show e (σ b) = e b from AlgHom.congr_fun he b]
      map_add' := ?_
      map_smul' := ?_ }
  · intro D F
    apply Derivation.ext
    intro a
    rfl
  · intro c D
    apply Derivation.ext
    intro a
    rfl

@[simp]
theorem fixedPointDerivationAction_apply (e : A →ₐ[ℂ] ℂ) (σ : A ≃ₐ[ℂ] A)
    (he : e.comp σ.toAlgHom = e) (D : PointDerivation e) (a : A) :
    fixedPointDerivationAction e σ he D a = D (σ a) := rfl

/-- At a fixed point, a conormal covector of vertical weight one is the
differential of a weight-one defining equation, provided the ambient
coordinate ring is spanned by homogeneous elements. -/
theorem exists_weightOne_equationDifferential_eq_of_conormal
    (e : A →ₐ[ℂ] ℂ) [FiniteDimensional ℂ (PointDerivation e)]
    (he : ∀ t : ℂˣ, e.comp (τ t).toAlgHom = e)
    (I : Ideal A) (hStable : ∀ t : ℂˣ, Set.MapsTo (τ t) (I : Set A) I)
    (hSpan : verticalWeightSpan τ = ⊤) (ξ : Module.Dual ℂ (PointDerivation e))
    (hξ : ∀ v : PointDerivation e, (∀ a ∈ I, v a = 0) → ξ v = 0)
    (hWeight : ∀ t : ℂˣ, (fixedPointDerivationAction e (τ t) (he t)).dualMap ξ = (t : ℂ) • ξ) :
    ∃ f ∈ I, equationDifferential e f = ξ ∧ HasVerticalWeight τ 1 f := by
  obtain ⟨f, hf, hd⟩ := exists_equationDifferential_eq_of_conormal e I ξ hξ
  have hF : f ∈ verticalWeightSpan τ := hSpan ▸ Submodule.mem_top
  obtain ⟨s, a, w, hSum, hw⟩ := exists_verticalWeight_decomposition τ hF
  let t₀ : ℂˣ := Units.mk0 2 (by norm_num)
  let U := (fixedPointDerivationAction e (τ t₀) (he t₀)).dualMap
  have hD (a : A) : equationDifferential e (τ t₀ a) = U (equationDifferential e a) := by
    apply LinearMap.ext
    intro v
    rfl
  have hSep (i : s) (hi : (t₀ : ℂ) ^ w i = (t₀ : ℂ)) :
      (fun t : ℂˣ ↦ (t : ℂ) ^ w i) = (fun t : ℂˣ ↦ (t : ℂ)) := by
    have h2 : (2 : ℝ) ^ w i = (2 : ℝ) ^ (1 : ℤ) := by
      change (2 : ℂ) ^ w i = 2 at hi
      apply Complex.ofReal_injective
      change Complex.ofRealHom ((2 : ℝ) ^ w i) = Complex.ofRealHom ((2 : ℝ) ^ (1 : ℤ))
      simpa only [map_zpow₀, map_ofNat, zpow_one] using hi
    have hOne : w i = 1 := zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num) h2
    simp [hOne]
  obtain ⟨f', hf', hd', hw'⟩ := exists_homogeneous_lift_of_finite_weight_decomposition
    (fun t ↦ (τ t).toLinearMap) t₀ (fun t : ℂˣ ↦ (t : ℂ)) (I.restrictScalars ℂ)
    (hStable t₀) (equationDifferential e) U hD f hf (hd ▸ hWeight t₀) a
    (fun i t ↦ (t : ℂ) ^ w i) hSum hw hSep
  refine ⟨f', hf', hd'.trans hd, fun t ↦ ?_⟩
  rw [zpow_one]
  exact hw' t

end QtSelection.Geometry.HamiltonianFlow
