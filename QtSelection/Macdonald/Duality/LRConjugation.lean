import QtSelection.Macdonald.Duality.DiagonalSwap
import QtSelection.Macdonald.Duality.StructureCoefficients
import QtSelection.Macdonald.Norm.OmegaEvaluation
import QtSelection.Macdonald.StableClassicalLR
import QtSelection.LR.Horn.IndexSets.Schur

/-!
# Transpose symmetry of Littlewood–Richardson coefficients

The transpose relation for Macdonald coefficients specializes along the
diagonal. Parameter exchange is trivial on this residue field, and all
normalized hook factors have residue one.
-/

noncomputable section

namespace QtSelection.Macdonald

open FirstOrder YoungDiagram

private theorem map_unit_div {K : Type*} [Field K] (f : DiagonalLocal →+* K)
    (u v : DiagonalLocalˣ) :
    f ((u / v : DiagonalLocalˣ) : DiagonalLocal) = f u / f v := by
  change (Units.map f.toMonoidHom (u / v) : Kˣ).val = _
  rw [map_div, Units.val_div_eq_div_val]
  rfl

private theorem residue_localHookRatio (h : Hook) : residue (localHookRatio h : DiagonalLocal) = 1 := by
  have hprod : localHookProduct (Finsupp.single h 1) = localHookRatio h := by
    simp [localHookProduct, Finsupp.prod_single_index]
  change (jet (localHookRatio h : DiagonalLocal)).fst = 1
  rw [← hprod, jet_localHookProduct]
  rfl

private def localDiagramHookNorm (D : YoungDiagram) : DiagonalLocalˣ :=
  ∏ s ∈ D.cells, (1 / localHookRatio (hook D s))

private theorem residue_localDiagramHookNorm (D : YoungDiagram) :
    residue (localDiagramHookNorm D : DiagonalLocal) = 1 := by
  classical
  rw [localDiagramHookNorm, Units.coe_prod, map_prod]
  apply Finset.prod_eq_one
  intro s _
  rw [map_unit_div, residue_localHookRatio]
  simp

private theorem toParameterField_localDiagramHookNorm (D : YoungDiagram) :
    toParameterField (localDiagramHookNorm D : DiagonalLocal) =
      diagramUpperProduct D / diagramLowerProduct D := by
  classical
  rw [localDiagramHookNorm, Units.coe_prod, map_prod, diagramUpperProduct, diagramLowerProduct,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro s _
  rw [map_unit_div, toParameterField_localHookRatio, Units.val_one, map_one, one_div,
    hookRatio, inv_div]

private theorem exists_diagonalLR (lam mu nu : YoungDiagram) :
    ∃ a : DiagonalLocal, toParameterField a = stableStructureCoeff lam mu nu ∧
      residue a = (LR.coefficient lam mu nu : DiagonalField) := by
  obtain ⟨_, a, _, ha, _, hres⟩ := stableStructureCoeff_regular_with_lrCoefficient lam mu nu
  exact ⟨diagonalLocalEquiv a, (toParameterField_diagonalLocalEquiv a).trans ha, by
    rw [residue_diagonalLocalEquiv, hres, map_natCast]⟩

private theorem coefficient_conjugate_partition {d e : ℕ} (lam : d.Partition) (mu : e.Partition)
    (nu : (d + e).Partition) :
    LR.coefficient (ofPartition lam.conjugate) (ofPartition mu.conjugate) (ofPartition nu.conjugate) =
      LR.coefficient (ofPartition lam) (ofPartition mu) (ofPartition nu) := by
  let A := ofPartition lam
  let B := ofPartition mu
  let C := ofPartition nu
  let A' := ofPartition lam.conjugate
  let B' := ofPartition mu.conjugate
  let C' := ofPartition nu.conjugate
  obtain ⟨f, hf, hfres⟩ := exists_diagonalLR A B C
  obtain ⟨f', hf', hf'res⟩ := exists_diagonalLR A' B' C'
  let u := localDiagramHookNorm A * localDiagramHookNorm B / localDiagramHookNorm C
  have hu : toParameterField (u : DiagonalLocal) =
      (diagramUpperProduct A / diagramLowerProduct A) *
        (diagramUpperProduct B / diagramLowerProduct B) /
        (diagramUpperProduct C / diagramLowerProduct C) := by
    dsimp only [u]
    rw [map_unit_div, Units.val_mul, map_mul, toParameterField_localDiagramHookNorm,
      toParameterField_localDiagramHookNorm, toParameterField_localDiagramHookNorm]
  have hures : residue (u : DiagonalLocal) = 1 := by
    dsimp only [u]
    rw [map_unit_div, Units.val_mul, map_mul, residue_localDiagramHookNorm,
      residue_localDiagramHookNorm, residue_localDiagramHookNorm, one_mul, div_one]
  have hF : f = (u : DiagonalLocal) * swapDiagonalParameters f' := by
    apply toParameterField_injective
    rw [hf, map_mul, toParameterField_swapDiagonalParameters, hf', hu]
    simpa only [stableMacdonaldNorm, stableMacdonaldPBasis_pairing_self_eq_hookNorm] using
      stableStructureCoeff_transpose_norm_ratio (le_rfl (a := d + e)) lam mu nu
  have hRes := congrArg residue hF
  rw [map_mul, hures, one_mul, residue_swapDiagonalParameters, hfres, hf'res] at hRes
  exact_mod_cast hRes.symm

end QtSelection.Macdonald

namespace QtSelection.LR

open YoungDiagram

/-- Simultaneously transposing the three diagrams preserves their LR coefficient. -/
theorem coefficient_transpose (lam mu nu : YoungDiagram) :
    coefficient lam.transpose mu.transpose nu.transpose = coefficient lam mu nu := by
  by_cases h : nu.card = lam.card + mu.card
  · simpa only [ofPartition_conjugate, ofPartition_toPartition] using
      Macdonald.coefficient_conjugate_partition (lam.toPartition rfl)
        (mu.toPartition rfl) (nu.toPartition h)
  · have h' : nu.transpose.card ≠ lam.transpose.card + mu.transpose.card := by
      simpa only [card_transpose] using h
    rw [coefficient_eq_zero_of_card_ne h', coefficient_eq_zero_of_card_ne h]

namespace Horn

/-- The complemented two-block index sets have the original LR coefficient. -/
theorem coefficient_twoBlockComplements {r₁ r₂ : ℕ}
    (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂)))
    (hK : K.card = I.card + J.card) :
    coefficient (pi (padRight (appendChosen Iᶜ (r₂ - J.card)) J.card))
        (pi (padRight (appendChosen Jᶜ (r₁ - I.card)) I.card)) (pi Kᶜ) =
      coefficient (pi I) (pi J) (pi K) := by
  rw [coefficient_twoBlockComplements_transposed I J K hK, coefficient_transpose]

end Horn
end QtSelection.LR
