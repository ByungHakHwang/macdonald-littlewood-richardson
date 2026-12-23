import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# Evaluation on the finite orbit for the Tanisaki quotient

The orbit assigns the labels to rows with multiplicities given by their
lengths. Distinct row coordinates allow interpolation of every function
on the orbit.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

/-- Assign the ordered labels to rows with their specified multiplicities. -/
abbrev TanisakiOrbit (μ : YoungDiagram) (H : ℕ) :=
  {a : OrderedLabel.{u} μ.card → Fin H //
    ∀ j, (Finset.univ.filter fun i ↦ a i = j).card = μ.rowLen j}

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ}

local notation "Labels" => OrderedLabel μ.card
local notation "Orbit" => TanisakiOrbit μ H

private def tanisakiOrbitRelabelMap (σ : Equiv.Perm Labels) (a : TanisakiOrbit.{u} μ H) :
    TanisakiOrbit.{u} μ H :=
  ⟨a.val ∘ σ.symm, fun j ↦ by
    have hmap :
        (Finset.univ.filter fun i ↦ a.val (σ.symm i) = j).map σ.symm.toEmbedding =
          Finset.univ.filter fun i ↦ a.val i = j := by
      ext i
      simp [Finset.mem_map_equiv]
    exact (Finset.card_map _).symm.trans ((congrArg Finset.card hmap).trans (a.property j))⟩

/-- Permute the labels of an assignment by inverse reindexing. -/
def tanisakiOrbitRelabel (σ : Equiv.Perm Labels) : TanisakiOrbit.{u} μ H ≃ TanisakiOrbit.{u} μ H :=
  ⟨tanisakiOrbitRelabelMap μ σ, tanisakiOrbitRelabelMap μ σ.symm,
    fun a ↦ Subtype.ext (funext fun i ↦ congrArg a.val (σ.symm_apply_apply i)),
    fun a ↦ Subtype.ext (funext fun i ↦ congrArg a.val (σ.apply_symm_apply i))⟩

theorem tanisakiOrbitRelabel_apply (σ : Equiv.Perm Labels) (a : TanisakiOrbit.{u} μ H)
    (i : Labels) :
    (tanisakiOrbitRelabel μ σ a).val i = a.val (σ.symm i) :=
  rfl

/-- Evaluate a polynomial at every labelled assignment, using the supplied row values. -/
def tanisakiOrbitEval (z : Fin H → K) : MvPolynomial Labels K →ₐ[K] (Orbit → K) :=
  AlgHom.pi fun a : Orbit ↦ aeval (z ∘ a.val)

@[simp]
theorem tanisakiOrbitEval_apply (z : Fin H → K) (p : MvPolynomial Labels K) (a : Orbit) :
    tanisakiOrbitEval K μ z p a = aeval (z ∘ a.val) p :=
  rfl

/-- Dimension of the function algebra on the orbit. -/
theorem finrank_tanisakiOrbitFunctions (H : ℕ) :
    Module.finrank K (TanisakiOrbit.{u} μ H → K) = Fintype.card (TanisakiOrbit.{u} μ H) :=
  Module.finrank_pi K

private def tanisakiOrbitIndicator (z : Fin H → K) (a : Orbit) : MvPolynomial Labels K :=
  ∏ i : Labels, ∏ j ∈ Finset.univ.erase (a.val i),
    C ((z (a.val i) - z j)⁻¹) * (X i - C (z j))

private theorem tanisakiOrbitEval_indicator (z : Fin H → K) (hz : Function.Injective z)
    (a b : Orbit) :
    tanisakiOrbitEval K μ z (tanisakiOrbitIndicator K μ z a) b = if a = b then 1 else 0 := by
  classical
  rw [tanisakiOrbitEval_apply, tanisakiOrbitIndicator, map_prod]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i _
    rw [map_prod]
    apply Finset.prod_eq_one
    intro j hj
    have h : z (a.val i) - z j ≠ 0 :=
      sub_ne_zero.mpr fun he ↦ (Finset.ne_of_mem_erase hj) (hz he).symm
    simpa only [map_mul, map_sub, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, Function.comp_apply]
      using inv_mul_cancel₀ h
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ : ∃ i, a.val i ≠ b.val i :=
      not_forall.mp fun h ↦ hab (Subtype.ext (funext h))
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩) ?_
    simp only [map_mul, map_sub, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply, Function.comp_apply,
      sub_self, mul_zero]

/-- The coordinates separate the orbit points, so they generate its function algebra. -/
theorem tanisakiOrbitEval_surjective (z : Fin H → K) (hz : Function.Injective z) :
    Function.Surjective (tanisakiOrbitEval K μ z) := by
  classical
  intro f
  refine ⟨∑ a : Orbit, C (f a) * tanisakiOrbitIndicator K μ z a, ?_⟩
  funext b
  rw [map_sum]
  simp only [Finset.sum_apply, map_mul, Pi.mul_apply, tanisakiOrbitEval_apply K μ z (C _),
    aeval_C, Algebra.algebraMap_self, RingHom.id_apply, tanisakiOrbitEval_indicator K μ z hz, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (ite_eq_left (Finset.mem_univ b))

end QtSelection.Geometry.Column
