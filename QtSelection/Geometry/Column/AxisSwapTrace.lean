import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.MonomialFiberCharacter

/-!
# The graded fibre trace under exchange of the axes

An algebra equivalence exchanging the two ordered coordinates and carrying
the label bijection intertwines the corresponding torus and label actions.
Their trace polynomials therefore agree with the two weights interchanged.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial Representable

universe u

variable (K : Type u) [Field K] (μ ν : YoungDiagram)

local notation "F" => monomialIsospectralFiberRing K μ
local notation "G" => monomialIsospectralFiberRing K ν
local notation "D" => diagramFerrersIndex μ
local notation "E" => diagramFerrersIndex ν

variable (hμ : 0 < μ.card) (hν : 0 < ν.card)
variable (e : OrderedLabel.{u} μ.card ≃ OrderedLabel.{u} ν.card)
variable (φ : monomialIsospectralFiberRing K μ ≃ₐ[K] monomialIsospectralFiberRing K ν)

/-- Exchange of axes and relabelling conjugate the combined torus and permutation actions. -/
theorem trace_monomialFiber_exchangeAxes
    (hφ : ∀ i b, φ (monomialIsospectralFiberCoordinate K μ (i, b)) =
      monomialIsospectralFiberCoordinate K ν (e i, !b))
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (a b : Kˣ) :
    LinearMap.trace K F
        (monomialIsospectralFiberTorusRepresentation K μ (a, b) *
          monomialIsospectralFiberLabelRepresentation K μ hμ σ) =
      LinearMap.trace K G
        (monomialIsospectralFiberTorusRepresentation K ν (b, a) *
          monomialIsospectralFiberLabelRepresentation K ν hν (e.permCongr σ)) := by
  let _ : Algebra (CoordinateRing K (ferrersWords D)) K := monomialChartPointAlgebra K μ
  let _ : Algebra (CoordinateRing K (ferrersWords E)) K := monomialChartPointAlgebra K ν
  let f : F →ₐ[K] F := (monomialIsospectralFiberScale K μ a b).comp (orderedChartFiberRelabel K D K σ)
  let g : G →ₐ[K] G := (monomialIsospectralFiberScale K ν b a).comp
    (orderedChartFiberRelabel K E K (e.permCongr σ))
  have hIntertwine : φ.toAlgHom.comp f = g.comp φ.toAlgHom := by
    apply monomialFiber_algHom_ext K μ
    rintro ⟨i, j⟩
    change φ (monomialIsospectralFiberScale K μ a b
      (orderedChartFiberRelabel K D K σ (monomialIsospectralFiberCoordinate K μ (i, j)))) =
      monomialIsospectralFiberScale K ν b a
        (orderedChartFiberRelabel K E K (e.permCongr σ) (φ (monomialIsospectralFiberCoordinate K μ (i, j))))
    rw [hφ, orderedChartFiberRelabel_coordinate, orderedChartFiberRelabel_coordinate,
      monomialIsospectralFiberScale_coordinate, monomialIsospectralFiberScale_coordinate,
      map_smul, hφ, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    cases j <;> rfl
  have hConj : φ.toLinearEquiv.conj f.toLinearMap = g.toLinearMap := by
    apply LinearMap.ext
    intro x
    change φ (f (φ.symm x)) = g x
    have h := DFunLike.congr_fun hIntertwine (φ.symm x)
    change φ (f (φ.symm x)) = g (φ (φ.symm x)) at h
    rw [φ.apply_symm_apply] at h
    exact h
  change LinearMap.trace K F f.toLinearMap = LinearMap.trace K G g.toLinearMap
  rw [← hConj, LinearMap.trace_conj']

/-- Exchanging axes interchanges the weights in the trace polynomial. -/
theorem eval_monomialFiberTracePolynomial_exchangeAxes [Infinite K]
    (hφ : ∀ i b, φ (monomialIsospectralFiberCoordinate K μ (i, b)) =
      monomialIsospectralFiberCoordinate K ν (e i, !b))
    (σ : Equiv.Perm (OrderedLabel.{u} μ.card)) (a b : Kˣ) :
    eval (CycleForm.pencilWeights (a : K) (b : K))
        (monomialIsospectralFiberTracePolynomial K μ hμ σ) =
      eval (CycleForm.pencilWeights (b : K) (a : K))
        (monomialIsospectralFiberTracePolynomial K ν hν (e.permCongr σ)) := by
  rw [eval_monomialIsospectralFiberTracePolynomial, eval_monomialIsospectralFiberTracePolynomial]
  exact trace_monomialFiber_exchangeAxes K μ ν hμ hν e φ hφ σ a b

end QtSelection.Geometry.MonomialChart.Atlas
