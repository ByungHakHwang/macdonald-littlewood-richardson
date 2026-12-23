import QtSelection.LR.Hive.Saturation.GenericWeights

/-!
# Linear recovery on a fixed set of tight rhombi

When the boundary, normalization, and selected rhombus slacks fix a hive
uniquely, the corresponding labels are a linear function of those data.
There are finitely many such recovery maps for a given triangle size.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

section LinearRecovery

variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Record boundary data together with the values of the selected rows. -/
def boundaryAndSelectedRows (B : E →ₗ[ℝ] F) (A : ι → E →ₗ[ℝ] ℝ) (S : Finset ι) :
    E →ₗ[ℝ] F × (↥S → ℝ) :=
  B.prod (LinearMap.pi fun i : ↥S ↦ A i.val)

theorem mem_ker_boundaryAndSelectedRows (B : E →ₗ[ℝ] F) (A : ι → E →ₗ[ℝ] ℝ)
    (S : Finset ι) (x : E) : x ∈ (boundaryAndSelectedRows B A S).ker ↔
      B x = 0 ∧ ∀ i ∈ S, A i x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun i hi ↦ congrFun (congrArg Prod.snd h) ⟨i, hi⟩⟩
  · rintro ⟨hB, hA⟩
    exact Prod.ext hB (funext fun i ↦ hA i.val i.property)

/-- Recover a vector from its boundary data when the selected row values are zero. -/
noncomputable def recoverOnZeroRows (B : E →ₗ[ℝ] F) (A : ι → E →ₗ[ℝ] ℝ)
    (S : Finset ι) : F →ₗ[ℝ] E :=
  (boundaryAndSelectedRows B A S).leftInverse.comp (LinearMap.inl ℝ F (↥S → ℝ))

theorem recoverOnZeroRows_apply (B : E →ₗ[ℝ] F) (A : ι → E →ₗ[ℝ] ℝ) (S : Finset ι)
    (hKernel : (boundaryAndSelectedRows B A S).ker = ⊥) {x : E}
    (hZero : ∀ i ∈ S, A i x = 0) : recoverOnZeroRows B A S (B x) = x := by
  have hData : boundaryAndSelectedRows B A S x = (B x, 0) :=
    Prod.ext rfl (funext fun i ↦ hZero i.val i.property)
  change (boundaryAndSelectedRows B A S).leftInverse (B x, 0) = x
  rw [← hData]
  exact LinearMap.leftInverse_apply_of_inj hKernel x

end LinearRecovery

variable {n : ℕ}

private def boundaryWithOrigin (n : ℕ) :
    (Vertex n → ℝ) →ₗ[ℝ] HiveBoundary n ℝ × ℝ :=
  (boundaryLinearMap n).prod (LinearMap.proj (Vertex.origin n))

theorem fixedDirectionSpace_eq_ker (S : Finset (RhombusIndex n)) :
    fixedDirectionSpace S = (boundaryAndSelectedRows (boundaryWithOrigin n) rhombusSlack S).ker := by
  ext x
  rw [mem_fixedDirectionSpace_iff, mem_ker_boundaryAndSelectedRows]
  constructor
  · rintro ⟨hO, hB, hS⟩
    exact ⟨Prod.ext hB hO, hS⟩
  · rintro ⟨h, hS⟩
    exact ⟨congrArg Prod.snd h, congrArg Prod.fst h, hS⟩

/-- For each choice of rhombi, take the linear formula recovered by setting
their slacks to zero and keeping the origin fixed. -/
noncomputable def recoverHiveLabels (S : Finset (RhombusIndex n)) :
    HiveBoundary n ℝ →ₗ[ℝ] (Vertex n → ℝ) :=
  (recoverOnZeroRows (boundaryWithOrigin n) rhombusSlack S).comp
    (LinearMap.inl ℝ (HiveBoundary n ℝ) ℝ)

/-- Any normalized hive with these zero slacks is given by the corresponding
recovery map when the boundary-preserving fixed direction space is zero. -/
theorem recoverHiveLabels_apply {S : Finset (RhombusIndex n)}
    (hKernel : fixedDirectionSpace S = ⊥) (h : Hive n ℝ)
    (hTight : ∀ r ∈ S, rhombusSlack r h.val = 0) :
    recoverHiveLabels S (boundary h) = h.val := by
  have hData : boundaryWithOrigin n h.val = (boundary h, 0) := Prod.ext rfl h.apply_origin
  rw [fixedDirectionSpace_eq_ker] at hKernel
  change recoverOnZeroRows (boundaryWithOrigin n) rhombusSlack S (boundary h, 0) = h.val
  rw [← hData]
  exact recoverOnZeroRows_apply _ _ _ hKernel hTight

/-- The selected tight rows of a uniquely maximizing hive fix its labels. -/
theorem fixedDirectionSpace_tightRhombi_eq_bot_of_unique_max {b : HiveBoundary n ℝ}
    (h : Fibre b) (w : Vertex n → ℝ)
    (hMax : ∀ g : Fibre b, vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val)
    (hUnique : ∀ g : Fibre b, vertexFunctional w g.val.val = vertexFunctional w h.val.val →
      g = h) : fixedDirectionSpace (tightRhombi h.val.val) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨hO, hB, hRh⟩ := (mem_fixedDirectionSpace_iff _ _).mp hv
  have hMax' (g : Fibre (boundary h.val)) :
      vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val :=
    hMax ⟨g.val, g.property.trans h.property⟩
  have hFunction := vertexFunctional_vanishes_on_tightDirections h.val w hMax' hv
  obtain ⟨ε, hε, g, hg⟩ := (exists_positiveStep_iff h.val v hO hB).mpr fun r hr ↦
    le_of_eq (hRh r ((mem_tightRhombi _ _).mpr hr)).symm
  let gB : Fibre b := ⟨g.val, g.property.trans h.property⟩
  have hgMax : vertexFunctional w gB.val.val = vertexFunctional w h.val.val := by
    change vertexFunctional w g.val.val = vertexFunctional w h.val.val
    rw [hg, map_add, map_smul, hFunction, smul_zero, add_zero]
  have hLabels : g.val.val = h.val.val :=
    congrArg (fun x : Fibre b ↦ x.val.val) (hUnique gB hgMax)
  rw [hg] at hLabels
  have hv0 : ε • v = 0 := add_left_cancel (hLabels.trans (add_zero _).symm)
  exact (smul_eq_zero.mp hv0).resolve_left (ne_of_gt hε)

end QtSelection.LR.Hive.Saturation
