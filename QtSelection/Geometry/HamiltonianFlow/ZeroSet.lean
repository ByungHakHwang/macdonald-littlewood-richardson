import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Preservation of defining equations by local integral curves
-/

open Filter Set
open scoped NNReal Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A solution of a homogeneous linear ODE with bounded operator norm that
vanishes at one interior time vanishes throughout the interval. -/
theorem linearODE_eqOn_zero {A : ℝ → F →L[ℝ] F} {f : ℝ → F}
    {a b t₀ : ℝ} {K : ℝ≥0} (hK : ∀ t ∈ Ioo a b, ‖A t‖₊ ≤ K)
    (ht₀ : t₀ ∈ Ioo a b) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (A t (f t)) t)
    (hzero : f t₀ = 0) : EqOn f (fun _ ↦ 0) (Ioo a b) := by
  apply ODE_solution_unique_of_mem_Ioo (v := fun t x ↦ A t x)
    (s := fun _ ↦ univ) (K := K)
  · exact fun t ht ↦ ((A t).lipschitzWith.weaken (hK t ht)).lipschitzOnWith
  · exact ht₀
  · exact fun t ht ↦ ⟨hf t ht, mem_univ _⟩
  · intro t _
    simpa only [map_zero, mem_univ, and_true] using (hasDerivAt_const t (0 : F))
  · exact hzero

/-- A homogeneous linear ODE with continuous coefficients has the zero germ
as its unique solution germ with zero initial condition. -/
theorem linearODE_eq_zero_eventually {A : ℝ → F →L[ℝ] F} {f : ℝ → F} {t₀ : ℝ}
    (hA : ContinuousAt A t₀)
    (hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (A t (f t)) t)
    (hzero : f t₀ = 0) : f =ᶠ[𝓝 t₀] (fun _ ↦ 0) := by
  let K : ℝ≥0 := ‖A t₀‖₊ + 1
  have hK : ∀ᶠ t in 𝓝 t₀, ‖A t‖₊ ≤ K :=
    (hA.nnnorm.eventually_lt continuousAt_const (show ‖A t₀‖₊ < K by simp [K])).mono fun _ ht ↦ ht.le
  apply ODE_solution_unique_of_eventually (v := fun t x ↦ A t x)
    (s := fun _ ↦ univ) (K := K)
  · exact hK.mono fun t ht ↦ ((A t).lipschitzWith.weaken ht).lipschitzOnWith
  · exact hf.mono fun _ ht ↦ ⟨ht, mem_univ _⟩
  · exact Eventually.of_forall fun t ↦ by
      simpa only [map_zero, mem_univ, and_true] using (hasDerivAt_const t (0 : F))
  · exact hzero

/-- If differentiating the defining functions in the field direction gives
a continuous linear combination of those functions, every integral curve
starting in the zero set stays there as a germ. -/
theorem integralCurveAt_eq_zero_eventually {v : E → E} {g : E → F}
    {Dg : E → E →L[ℝ] F} {A : E → F →L[ℝ] F} {γ : ℝ → E} {t₀ : ℝ}
    (hγ : IsIntegralCurveAt γ (fun _ ↦ v) t₀)
    (hg : ∀ᶠ x in 𝓝 (γ t₀), HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x))
    (hA : ContinuousAt A (γ t₀)) (hzero : g (γ t₀) = 0) :
    (fun t ↦ g (γ t)) =ᶠ[𝓝 t₀] (fun _ ↦ 0) := by
  have hContinuous := hγ.continuousAt
  apply linearODE_eq_zero_eventually (A := A ∘ γ) (hA.comp hContinuous) _ hzero
  filter_upwards [hγ, hContinuous.eventually hg] with t hdt hgt
  exact hgt.2 ▸ hgt.1.comp_hasDerivAt t hdt

/-- Along a trajectory on which the derivative equation and coefficient bound
hold, the whole open time interval is in the zero set if its initial value is. -/
theorem eqOn_zero_of_integralCurveOn {v : E → E} {g : E → F}
    {Dg : E → E →L[ℝ] F} {A : E → F →L[ℝ] F} {γ : ℝ → E}
    {U : Set E} {a b t₀ : ℝ} {K : ℝ≥0}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ v) (Ioo a b)) (hImage : MapsTo γ (Ioo a b) U)
    (hg : ∀ x ∈ U, HasFDerivAt g (Dg x) x ∧ Dg x (v x) = A x (g x))
    (hA : ∀ x ∈ U, ‖A x‖₊ ≤ K) (ht₀ : t₀ ∈ Ioo a b) (hzero : g (γ t₀) = 0) :
    EqOn (fun t ↦ g (γ t)) (fun _ ↦ 0) (Ioo a b) := by
  apply linearODE_eqOn_zero (A := A ∘ γ) (fun t ht ↦ hA (γ t) (hImage ht)) ht₀ _ hzero
  intro t ht
  have hd := (hγ t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  obtain ⟨hdg, h⟩ := hg (γ t) (hImage ht)
  exact h ▸ hdg.comp_hasDerivAt t hd

end QtSelection.Geometry.HamiltonianFlow
