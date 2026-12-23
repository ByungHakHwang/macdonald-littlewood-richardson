import QtSelection.Geometry.Punctual.NestedAdaptedLine

/-!
# Recovery of the nested point from the larger matrices and the residual line
-/

noncomputable section

open Matrix

namespace QtSelection.Geometry.Punctual

open MonomialChart.Representable NestedCommutator

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [DecidableEq ι]
variable {w : Option ι → ℕ × ℕ}
variable (E : IntermediateField K L) (P : AdaptedNestedPoint L w)

local notation "g" => E.val.toRingHom
local notation "Mat" => Matrix (Option ι) (Option ι)

private theorem exists_adaptedPointLift_of_coefficients
    (X Y : Mat E) (v : Option ι → E)
    (hX : X.map g = P.x.val) (hY : Y.map g = P.y.val) (hv : g ∘ v = P.vector) :
    ∃ Q : AdaptedNestedPoint E w, Q.map g = P := by
  let x : linePreserving (R := E) (ι := ι) := ⟨X,
    (mem_linePreserving_iff X).mpr fun i ↦ E.val.injective (by
      change (X.map g) (some i) none = 0
      rw [hX]
      exact (mem_linePreserving_iff P.x.val).mp P.x.property i)⟩
  let y : linePreserving (R := E) (ι := ι) := ⟨Y,
    (mem_linePreserving_iff Y).mpr fun i ↦ E.val.injective (by
      change (Y.map g) (some i) none = 0
      rw [hY]
      exact (mem_linePreserving_iff P.y.val).mp P.y.property i)⟩
  have hx : linePreservingMap g x = P.x := Subtype.ext hX
  have hy : linePreservingMap g y = P.y := Subtype.ext hY
  have hM : Function.Injective (fun M : Mat E ↦ M.map g) := by
    intro A B hab
    apply Matrix.ext
    intro i j
    exact E.val.injective (congrArg (fun T : Mat L ↦ T i j) hab)
  have hc : Commute x.val y.val := by
    change x.val * y.val = y.val * x.val
    apply hM
    change (g).mapMatrix (x.val * y.val) = (g).mapMatrix (y.val * x.val)
    rw [map_mul, map_mul]
    change X.map g * Y.map g = Y.map g * X.map g
    rw [hX, hY]
    exact P.commute.eq
  have hwords (r : ℕ × ℕ) :
      g ∘ ((word x y r).val *ᵥ v) = (word P.x P.y r).val *ᵥ P.vector := by
    rw [← word_mulVec_map, hx, hy, hv]
  let Q : AdaptedNestedPoint E w := {
    x := x
    y := y
    vector := v
    commute := hc
    someWord i := by
      funext j
      apply E.val.injective
      change (g ∘ ((word x y (w (some i))).val *ᵥ v)) j =
        g (((Pi.single (some i) (1 : E)) : Option ι → E) j)
      rw [hwords, P.someWord]
      by_cases h : j = some i <;> simp [h]
    lastWord := by
      apply E.val.injective
      change (g ∘ ((word x y (w none)).val *ᵥ v)) none = g 1
      rw [hwords, P.lastWord, map_one] }
  exact ⟨Q, AdaptedNestedPoint.ext_data hx hy hv⟩

/-- The adapted nested matrix point descends to any subfield containing the
larger Ferrers chart data and its normalized residual generator. -/
theorem exists_adaptedPointLift_of_larger_and_residual_entries_mem
    (hx : ∀ i j, P.largerPoint.x i j ∈ E)
    (hy : ∀ i j, P.largerPoint.y i j ∈ E)
    (hv : ∀ i, P.largerPoint.vector i ∈ E)
    (hres : ∀ i, adaptedResidualGenerator P i ∈ E) :
    ∃ Q : AdaptedNestedPoint E w, Q.map g = P := by
  let a : ι → E := fun i ↦ ⟨P.lastCoordinate i, by
    have h := hres (some i)
    rw [adaptedResidualGenerator_some] at h
    simpa only [neg_neg] using E.neg_mem h⟩
  let U := shearFrame a
  let U₀ := shearFrame P.lastCoordinate
  have hU : Units.map (g).mapMatrix.toMonoidHom U = U₀ := shearFrame_map g a
  have hInv : (↑U⁻¹ : Mat E).map g = ↑U₀⁻¹ := by
    let gm : (Mat E)ˣ →* (Mat L)ˣ := Units.map (g).mapMatrix.toMonoidHom
    have h : gm U⁻¹ = U₀⁻¹ := (map_inv gm U).trans (congrArg Inv.inv hU)
    exact congrArg (fun T : (Mat L)ˣ ↦ (T : Mat L)) h
  let X : Mat E := fun i j ↦ ⟨P.largerPoint.x i j, hx i j⟩
  let Y : Mat E := fun i j ↦ ⟨P.largerPoint.y i j, hy i j⟩
  let v : Option ι → E := fun i ↦ ⟨P.largerPoint.vector i, hv i⟩
  refine exists_adaptedPointLift_of_coefficients E P
    (frameConjugation U X) (frameConjugation U Y) ((↑U⁻¹ : Mat E) *ᵥ v) ?_ ?_ ?_
  · rw [frameConjugation_map, hU]
    exact frameConjugation_inv_symm U₀ P.x.val
  · rw [frameConjugation_map, hU]
    exact frameConjugation_inv_symm U₀ P.y.val
  · funext i
    change g (((↑U⁻¹ : Mat E) *ᵥ v) i) = P.vector i
    rw [(g).map_mulVec, hInv]
    change ((↑U₀⁻¹ : Mat L) *ᵥ ((↑U₀ : Mat L) *ᵥ P.vector)) i = P.vector i
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end QtSelection.Geometry.Punctual
