import QtSelection.Geometry.HamiltonianFlow.MonomialGraphHamiltonianTangent

/-!
# Bidegree orthogonality for the actual chart pairing
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas MonomialTangent Replication TraceBridge

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {n m : ℕ} (D : Role → YoungDiagram)
variable (L : FerrersIndex.{0} n) (R : FerrersIndex.{0} m) (O : FerrersIndex.{0} (n + m))
variable (hn : 0 < n) (hm : 0 < m) (hs : GraphDiagramSizes D n m)

local notation "𝒜" => TripleChartRing ℂ L R O
local notation "T" => DiagramTangentFamily ℂ D
local notation "scale" => tripleChartScale ℂ L R O
local notation "ambient" => chartTripleInclusion ℂ L R O hn hm (Nat.add_pos_left hn m)
local notation "signs" => tripleWedgeSign (K := ℂ) L R O
local notation "formX" => tripleWedgeX (K := ℂ) L R O
local notation "formY" => tripleWedgeY (K := ℂ) L R O
local notation "ω[" e "]" => pointedExactWedgeForm e signs formX formY

/-- The chart trace form on the three diagram tangent spaces. -/
def diagramChartWedge (p : 𝒜 →ₐ[ℂ] ℂ) (τ : PointDerivation p ≃ₗ[ℂ] T) :
    LinearMap.BilinForm ℂ T :=
  (pointedExactWedgeBilinForm p signs formX formY).compl₁₂ τ.symm.toLinearMap τ.symm.toLinearMap

theorem diagramChartWedge_apply (p : 𝒜 →ₐ[ℂ] ℂ) (τ : PointDerivation p ≃ₗ[ℂ] T) (x y : T) :
    diagramChartWedge D L R O p τ x y = ω[p] (τ.symm x) (τ.symm y) := rfl

/-- The diagram-coordinate chart form has torus weight `(-1,-1)` for
the native action on the diagram tangents. -/
theorem diagramChartWedge_torus (p : 𝒜 →ₐ[ℂ] ℂ) (τ : PointDerivation p ≃ₗ[ℂ] T)
    (hSpec : ∀ v, Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom) ≫ ambient =
      globalGraphTangentFamilyPoint ℂ D hn hm hs (τ v))
    (hp : ∀ s t : ℂˣ, p.comp (scale s t).toAlgHom = p)
    (s t : ℂˣ) (x y : T) :
    diagramChartWedge D L R O p τ (scaleTangentFamily ℂ D s t x) (scaleTangentFamily ℂ D s t y) =
      ((s : ℂ) ^ (-1 : ℤ) * (t : ℂ) ^ (-1 : ℤ)) * diagramChartWedge D L R O p τ x y := by
  have h (w : T) : fixedPointDerivationAction p (scale s⁻¹ t⁻¹) (hp s⁻¹ t⁻¹) (τ.symm w) =
      τ.symm (scaleTangentFamily ℂ D s t w) := by
    apply τ.injective
    rw [τ.apply_symm_apply, chartTangentEquiv_torus D L R O hn hm hs p τ hSpec]
    simp only [inv_inv, τ.apply_symm_apply]
  rw [diagramChartWedge_apply, diagramChartWedge_apply, ← h x, ← h y,
    tripleWedgeForm_fixedPointScale]
  simp only [Units.val_inv_eq_inv_val, zpow_neg_one]

/-- Bidegrees whose sum is outside `(-1,-1)` pair to zero for the chart
form on the three diagram tangent spaces. -/
theorem diagramChartWedge_eq_zero_of_bidegree
    (p : 𝒜 →ₐ[ℂ] ℂ) (τ : PointDerivation p ≃ₗ[ℂ] T)
    (hSpec : ∀ v, Spec.map (CommRingCat.ofHom (dualPointOfDerivation p v).toRingHom) ≫ ambient =
      globalGraphTangentFamilyPoint ℂ D hn hm hs (τ v))
    (hp : ∀ s t : ℂˣ, p.comp (scale s t).toAlgHom = p)
    (d e : ℤ × ℤ) (x y : T)
    (hx : x ∈ tangentFamilySector ℂ D d.1 d.2) (hy : y ∈ tangentFamilySector ℂ D e.1 e.2)
    (hdeg : d + e ≠ (-1, -1)) :
    diagramChartWedge D L R O p τ x y = 0 := by
  let B := diagramChartWedge D L R O p τ
  have hSector (k : ℤ × ℤ) (z : T) (hz : z ∈ tangentFamilySector ℂ D k.1 k.2) (s t : ℂˣ) :
      scaleTangentFamily ℂ D s t z = ((s : ℂ) ^ k.1 * (t : ℂ) ^ k.2) • z := by
    rw [scaleTangentFamily_of_mem_sector ℂ D s t hz, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val]
  exact bilinForm_eq_zero_of_bidegree_ne (fun s t ↦ scaleTangentFamily ℂ D s t) B (-1, -1) d e
    (diagramChartWedge_torus D L R O hn hm hs p τ hSpec hp) x y (hSector d x hx) (hSector e y hy) hdeg

end QtSelection.Geometry.HamiltonianFlow
