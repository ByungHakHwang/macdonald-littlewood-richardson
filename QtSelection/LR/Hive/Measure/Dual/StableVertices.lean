import QtSelection.LR.Hive.Measure.Dual.GridPlacement
import QtSelection.LR.Hive.Saturation.Flatspace.ContactSlabs

/-!
# Stability of coincident dual triangle vertices along a hive face

Equality of two dual triangle positions is equivalent to equality of
their supporting affine labels. Their contact gaps are nonnegative
linear functionals, so a gap that vanishes on a hive also vanishes
along every direction of its minimal face.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f g : Vertex n → ℝ}

/-- The nonnegative gap from a triangle's supporting plane to a hive label. -/
def contactGapLinear (t : UnitTriangle n) (p : Vertex n) : (Vertex n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (triangleAffine f t).atVertex p - f p
  map_add' f g := by
    cases t <;> simp only [triangleAffine, AffineLabel.atVertex, Pi.add_apply] <;> ring
  map_smul' a f := by
    cases t <;> simp only [triangleAffine, AffineLabel.atVertex, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring

/-- A nonnegative linear gap tight at a feasible point vanishes on its active directions. -/
theorem nonnegativeLinear_eq_zero_of_activeKernel
    (L : (Vertex n → ℝ) →ₗ[ℝ] ℝ)
    (hNonneg : ∀ z ∈ positiveHiveLabels n, 0 ≤ L z)
    (hf : f ∈ positiveHiveLabels n) (hzero : L f = 0)
    (hg : g ∈ activeKernel (hiveConstraint n) f) : L g = 0 := by
  have hd : g ∈ twoSidedDirections (positiveHiveLabels n) f := by
    unfold positiveHiveLabels
    rwa [twoSidedDirections_halfspaceCone _ hf]
  obtain ⟨t, ht, hp, hm⟩ := hd
  have hp' : 0 ≤ t * L g := by simpa [hzero] using hNonneg _ hp
  have hm' : 0 ≤ -(t * L g) := by simpa [hzero] using hNonneg _ hm
  exact le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.mp hm') ht)
    (nonneg_of_mul_nonneg_right hp' ht)

theorem reflectedDualPoint_triangle (f : Vertex n → ℝ) (t : UnitTriangle n) :
    reflectedDualPoint f (.inl t) =
      ((triangleAffine f t).deltaI, (triangleAffine f t).deltaJ + (triangleAffine f t).deltaI) := by
  apply Prod.ext <;> simp [reflectedDualPoint, reflectChart, dualPoint, triangleTranslation]
  ring

end QtSelection.LR.Hive.Measure.Inflation
