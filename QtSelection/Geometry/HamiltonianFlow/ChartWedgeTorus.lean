import QtSelection.Geometry.HamiltonianFlow.TripleChartTraceScaling
import QtSelection.Geometry.HamiltonianFlow.VerticalEquations

/-!
# Torus weights for the trace two-form at fixed chart points
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialTangent TraceBridge
open scoped TensorProduct

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

universe u

private theorem complexUnits_zpow_ext {p q : ℤ}
    (h : ∀ s : ℂˣ, (s : ℂ) ^ p = (s : ℂ) ^ q) : p = q := by
  let s := Units.mk0 ((2 : ℝ) : ℂ) (by norm_num)
  have hs : ((2 : ℝ) : ℂ) ^ p = ((2 : ℝ) : ℂ) ^ q := h s
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow] at hs
  exact (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    (Complex.ofReal_injective hs)

/-- In a homogeneous bilinear form, two eigenspaces pair to zero when
the sum of their degrees differs from the degree of the form. -/
theorem bilinForm_eq_zero_of_bidegree_ne {T : Type*} [AddCommMonoid T] [Module ℂ T]
    (ρ : ℂˣ → ℂˣ → T → T) (B : LinearMap.BilinForm ℂ T) (k d e : ℤ × ℤ)
    (hB : ∀ s t x y, B (ρ s t x) (ρ s t y) = ((s : ℂ) ^ k.1 * (t : ℂ) ^ k.2) * B x y)
    (x y : T) (hx : ∀ s t, ρ s t x = ((s : ℂ) ^ d.1 * (t : ℂ) ^ d.2) • x)
    (hy : ∀ s t, ρ s t y = ((s : ℂ) ^ e.1 * (t : ℂ) ^ e.2) • y)
    (hdeg : (d.1 + e.1, d.2 + e.2) ≠ k) : B x y = 0 := by
  by_contra hn
  have hEq (s t : ℂˣ) :
      ((s : ℂ) ^ (d.1 + e.1) * (t : ℂ) ^ (d.2 + e.2)) =
        ((s : ℂ) ^ k.1 * (t : ℂ) ^ k.2) := by
    apply mul_right_cancel₀ hn
    have h := hB s t x y
    rw [hx, hy] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [zpow_add₀ s.ne_zero, zpow_add₀ t.ne_zero]
    convert h using 1
    ring
  apply hdeg
  apply Prod.ext
  · exact complexUnits_zpow_ext fun s ↦ by simpa only [Units.val_one, one_zpow, mul_one] using hEq s 1
  · exact complexUnits_zpow_ext fun t ↦ by simpa only [Units.val_one, one_zpow, one_mul] using hEq 1 t

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {ι : Type*} [Fintype ι]

/-- The pointed regular two-form as a bilinear form on chart derivations. -/
def pointedExactWedgeBilinForm (e : A →ₐ[K] K) (c a b : ι → A) :
    LinearMap.BilinForm K (PointDerivation e) := by
  let : Algebra A K := e.toAlgebra
  refine LinearMap.mk₂ K (pointedExactWedgeForm e c a b) ?_ ?_ ?_ ?_
  · intro v w x
    simp only [pointedExactWedgeForm, Derivation.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro r v w
    simp only [pointedExactWedgeForm, Derivation.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro v w x
    simp only [pointedExactWedgeForm, Derivation.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro r v w
    simp only [pointedExactWedgeForm, Derivation.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp] theorem pointedExactWedgeBilinForm_apply (e : A →ₐ[K] K) (c a b : ι → A)
    (v w : PointDerivation e) :
    pointedExactWedgeBilinForm e c a b v w = pointedExactWedgeForm e c a b v w := rfl

variable {n m : ℕ} (D : FerrersIndex.{0} n) (E : FerrersIndex.{0} m)
variable (F : FerrersIndex.{0} (n + m)) (s t : ℂˣ)

local notation "𝒜" => TripleChartRing ℂ D E F
local notation "scale" => tripleChartScale ℂ D E F s t
local notation "signs" => tripleWedgeSign (K := ℂ) D E F
local notation "formX" => tripleWedgeX (K := ℂ) D E F
local notation "formY" => tripleWedgeY (K := ℂ) D E F
local notation "ω[" e "]" => pointedExactWedgeForm e signs formX formY

/-- At a fixed chart point the torus acts on the signed trace pairing by
the product of its two parameters. -/
theorem tripleWedgeForm_fixedPointScale (e : 𝒜 →ₐ[ℂ] ℂ)
    (he : e.comp (scale).toAlgHom = e) (v w : PointDerivation e) :
    ω[e] (fixedPointDerivationAction e scale he v)
      (fixedPointDerivationAction e scale he w) = ((s : ℂ) * (t : ℂ)) * ω[e] v w := by
  have h := tripleWedgeForm_scale D E F s t e v w
  simp only [pointedExactWedgeForm, restrictPointDerivation_apply,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h
  simp only [pointedExactWedgeForm, fixedPointDerivationAction_apply]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : e (scale (signs i)) = e (signs i) := AlgHom.congr_fun he (signs i)
  rw [hi]

end QtSelection.Geometry.HamiltonianFlow
