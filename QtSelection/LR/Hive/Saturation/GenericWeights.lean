import QtSelection.LR.Hive.Saturation.Perturbation

/-!
# Positive weights with a unique maximum on each real hive fibre

There are finitely many sets of tight rhombi. For each whose boundary-fixed
direction space is nonzero, choose one nonzero direction. Positive weights
simultaneously separate these finitely many directions by avoiding the roots
of finitely many univariate polynomials. A midpoint of distinct maximizers
would have a nonzero direction space annihilated by the chosen objective.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

noncomputable section

private theorem exists_positive_weights_avoiding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : κ → ι → ℝ) (hv : ∀ j, v j ≠ 0) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ j, (∑ i, w i * v j i) ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  let P (j : κ) : Polynomial ℝ := ∑ i, Polynomial.C (v j i) * Polynomial.X ^ (e i : ℕ)
  have hExp : Function.Injective (fun i : ι ↦ (e i : ℕ)) := Fin.val_injective.comp e.injective
  have hCoeff (j : κ) (i : ι) : (P j).coeff (e i : ℕ) = v j i := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hExp.eq_iff,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hP (j : κ) : P j ≠ 0 := by
    intro h
    apply hv j
    funext i
    rw [← hCoeff, h, Polynomial.coeff_zero]
    rfl
  let Q : Polynomial ℝ := ∏ j, P j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hP j)
  obtain ⟨t, ht, htQ⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite
    (Polynomial.finite_setOfPred_isRoot hQ)
  refine ⟨fun i ↦ t ^ (e i : ℕ), fun i ↦ pow_pos ht _, ?_⟩
  intro j hj
  apply htQ
  change Q.eval t = 0
  rw [show Q = ∏ j, P j from rfl, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  convert hj using 1
  exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)

variable {n : ℕ}

/-- Directions with zero normalization and boundary, leaving the indicated
rhombus slacks fixed. -/
def fixedDirectionSpace (S : Finset (RhombusIndex n)) : Submodule ℝ (Vertex n → ℝ) where
  carrier := {v | v (Vertex.origin n) = 0 ∧ boundaryLinearMap n v = 0 ∧
    ∀ r ∈ S, rhombusSlack r v = 0}
  zero_mem' := ⟨rfl, map_zero _, fun r _ ↦ map_zero (rhombusSlack r)⟩
  add_mem' := by
    rintro v u ⟨hvO, hvB, hvS⟩ ⟨huO, huB, huS⟩
    exact ⟨by simp [hvO, huO], by rw [map_add, hvB, huB, add_zero],
      fun r hr ↦ by rw [map_add, hvS r hr, huS r hr, add_zero]⟩
  smul_mem' := by
    rintro a v ⟨hvO, hvB, hvS⟩
    exact ⟨by simp [hvO], by rw [map_smul, hvB, smul_zero],
      fun r hr ↦ by rw [map_smul, hvS r hr, smul_zero]⟩

theorem mem_fixedDirectionSpace_iff (S : Finset (RhombusIndex n)) (v : Vertex n → ℝ) :
    v ∈ fixedDirectionSpace S ↔ v (Vertex.origin n) = 0 ∧ boundaryLinearMap n v = 0 ∧
      ∀ r ∈ S, rhombusSlack r v = 0 := Iff.rfl

/-- The finite set of rhombi with zero slack at a labeling. -/
def tightRhombi (f : Vertex n → ℝ) : Finset (RhombusIndex n) := by
  classical
  exact Finset.univ.filter (fun r ↦ rhombusSlack r f = 0)

@[simp] theorem mem_tightRhombi (f : Vertex n → ℝ) (r : RhombusIndex n) :
    r ∈ tightRhombi f ↔ rhombusSlack r f = 0 := by
  classical
  simp [tightRhombi]

/-- At a maximum, the objective vanishes on every boundary-fixed direction
that annihilates the tight rhombi. Both signed small steps are feasible. -/
theorem vertexFunctional_vanishes_on_tightDirections (h : Hive n ℝ) (w : Vertex n → ℝ)
    (hMax : ∀ g : Fibre (boundary h), vertexFunctional w g.val.val ≤ vertexFunctional w h.val)
    {v : Vertex n → ℝ} (hv : v ∈ fixedDirectionSpace (tightRhombi h.val)) :
    vertexFunctional w v = 0 := by
  obtain ⟨hO, hB, hR⟩ := (mem_fixedDirectionSpace_iff _ _).mp hv
  have hTight (r : RhombusIndex n) (hr : rhombusSlack r h.val = 0) : rhombusSlack r v = 0 :=
    hR r ((mem_tightRhombi _ _).mpr hr)
  obtain ⟨ε, hε, g, hg⟩ := (exists_positiveStep_iff h v hO hB).mpr
    (fun r hr ↦ le_of_eq (hTight r hr).symm)
  obtain ⟨η, hη, g', hg'⟩ := (exists_positiveStep_iff h (-v) (by simp [hO])
    (by rw [map_neg, hB, neg_zero])).mpr (fun r hr ↦ by rw [map_neg, hTight r hr, neg_zero])
  have hp := hMax g
  have hm := hMax g'
  rw [hg, map_add, map_smul, smul_eq_mul] at hp
  rw [hg', map_add, map_smul, map_neg, smul_eq_mul] at hm
  have hp' : ε * vertexFunctional w v ≤ 0 := by linarith only [hp]
  have hm' : η * -vertexFunctional w v ≤ 0 := by linarith only [hm]
  exact le_antisymm (nonpos_of_mul_nonpos_right hp' hε)
    (neg_nonpos.mp (nonpos_of_mul_nonpos_right hm' hη))

private def midpointHive (h g : Hive n ℝ) : Hive n ℝ := by
  refine ⟨(1 / 2 : ℝ) • (h.val + g.val), ?_, ?_⟩
  · simp
  · rw [rhombusConcave_iff_nonneg_rhombusSlack]
    have hh := (rhombusConcave_iff_nonneg_rhombusSlack _).mp h.rhombusConcave
    have hg := (rhombusConcave_iff_nonneg_rhombusSlack _).mp g.rhombusConcave
    intro r
    rw [map_smul, map_add, smul_eq_mul]
    exact mul_nonneg (by norm_num) (add_nonneg (hh r) (hg r))

private theorem boundary_midpointHive {h g : Hive n ℝ} (hB : boundary h = boundary g) :
    boundary (midpointHive h g) = boundary h := by
  change boundaryLinearMap n ((1 / 2 : ℝ) • (h.val + g.val)) = boundaryLinearMap n h.val
  have h' : boundaryLinearMap n g.val = boundaryLinearMap n h.val := hB.symm
  rw [map_smul, map_add, h', ← two_smul ℝ, smul_smul]
  norm_num

private theorem sub_mem_fixedDirectionSpace_midpoint {h g : Hive n ℝ}
    (hB : boundary h = boundary g) :
    h.val - g.val ∈ fixedDirectionSpace (tightRhombi (midpointHive h g).val) := by
  apply (mem_fixedDirectionSpace_iff _ _).mpr
  refine ⟨by simp, ?_, ?_⟩
  · rw [map_sub]
    exact sub_eq_zero.mpr hB
  · intro r hr
    have h0 := (mem_tightRhombi _ _).mp hr
    change rhombusSlack r ((1 / 2 : ℝ) • (h.val + g.val)) = 0 at h0
    rw [map_smul, map_add, smul_eq_mul] at h0
    have hx := (rhombusConcave_iff_nonneg_rhombusSlack _).mp h.rhombusConcave r
    have hy := (rhombusConcave_iff_nonneg_rhombusSlack _).mp g.rhombusConcave r
    rw [map_sub]
    linarith

/-- A weight distinguishing some direction in every nonzero fixed-direction
space has a unique maximum over every nonempty fibre. -/
theorem existsUnique_maximum_of_avoids_fixedDirections (w : Vertex n → ℝ)
    (hAvoid : ∀ S : Finset (RhombusIndex n), fixedDirectionSpace S ≠ ⊥ →
      ∃ v ∈ fixedDirectionSpace S, vertexFunctional w v ≠ 0)
    (b : HiveBoundary n ℝ) (hb : Nonempty (Fibre b)) :
    ∃! h : Fibre b, ∀ g : Fibre b, vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val := by
  obtain ⟨h, hh⟩ := exists_maximizer hb (continuous_vertexFunctional w)
  refine ⟨h, hh, fun g hg ↦ ?_⟩
  by_contra hne
  have hB : boundary h.val = boundary g.val := h.property.trans g.property.symm
  let m := midpointHive h.val g.val
  have hmB : boundary m = b := (boundary_midpointHive hB).trans h.property
  have hmVal : vertexFunctional w m.val = vertexFunctional w h.val.val := by
    change vertexFunctional w ((1 / 2 : ℝ) • (h.val.val + g.val.val)) =
      vertexFunctional w h.val.val
    have hEq := le_antisymm (hh g) (hg h)
    rw [map_smul, map_add, smul_eq_mul, hEq]
    linarith
  have hmMax (q : Fibre (boundary m)) : vertexFunctional w q.val.val ≤ vertexFunctional w m.val := by
    rw [hmVal]
    exact hh ⟨q.val, q.property.trans hmB⟩
  have hNontrivial : fixedDirectionSpace (tightRhombi m.val) ≠ ⊥ := by
    intro hbot
    have hDir := sub_mem_fixedDirectionSpace_midpoint hB
    change h.val.val - g.val.val ∈ fixedDirectionSpace (tightRhombi m.val) at hDir
    rw [hbot, Submodule.mem_bot] at hDir
    exact hne (Subtype.ext (Subtype.ext (sub_eq_zero.mp hDir).symm))
  obtain ⟨v, hv, hNonzero⟩ := hAvoid _ hNontrivial
  exact hNonzero (vertexFunctional_vanishes_on_tightDirections m w hmMax hv)


/-- A strictly positive weighting avoiding all nonzero fixed-direction spaces. -/
theorem exists_positive_weights_avoiding_fixedDirections (n : ℕ) :
    ∃ w : Vertex n → ℝ, (∀ p, 0 < w p) ∧
      ∀ S : Finset (RhombusIndex n), fixedDirectionSpace S ≠ ⊥ →
        ∃ v ∈ fixedDirectionSpace S, vertexFunctional w v ≠ 0 := by
  classical
  let κ := {S : Finset (RhombusIndex n) // fixedDirectionSpace S ≠ ⊥}
  let _ : Fintype κ := Fintype.ofFinite κ
  have hExists (S : κ) : ∃ v : Vertex n → ℝ, v ∈ fixedDirectionSpace S.1 ∧ v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot S.2
  choose v hvMem hvNonzero using hExists
  obtain ⟨w, hwPos, hwAvoid⟩ := exists_positive_weights_avoiding v hvNonzero
  refine ⟨w, hwPos, fun S hS ↦ ?_⟩
  let i : κ := ⟨S, hS⟩
  exact ⟨v i, hvMem i, by simpa only [vertexFunctional_apply] using hwAvoid i⟩

/-- One strictly positive weighting has a unique maximizer on each nonempty
real hive fibre of the given triangle size. -/
theorem exists_positive_weights_unique_maximum (n : ℕ) :
    ∃ w : Vertex n → ℝ, (∀ p, 0 < w p) ∧
      ∀ b : HiveBoundary n ℝ, Nonempty (Fibre b) →
        ∃! h : Fibre b, ∀ g : Fibre b, vertexFunctional w g.val.val ≤ vertexFunctional w h.val.val := by
  obtain ⟨w, hPos, hAvoid⟩ := exists_positive_weights_avoiding_fixedDirections n
  exact ⟨w, hPos, existsUnique_maximum_of_avoids_fixedDirections w hAvoid⟩

end
end QtSelection.LR.Hive.Saturation
