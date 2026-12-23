import QtSelection.Geometry.RowPolynomial.HornBoundaryPresentation
import QtSelection.LR.Cone.Support
import QtSelection.LR.Horn.RationalDensity

/-!
# Inclusion of the two-block Horn cone in the positive hive cone

For the corner bound, sufficiency of the Horn tests is enough: inclusion of
cones gives inclusion of their two-sided directions at the diagram point.
-/

namespace QtSelection.Geometry.RowPolynomials

open QtSelection.LR QtSelection.LR.Horn QtSelection.LR.Cone

set_option maxHeartbeats 1000000

variable {r₁ r₂ : ℕ}

private theorem padSpectrum_dist_lt {g n : ℕ} {a b : Fin g → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, |a i - b i| < ε) : dist (padSpectrum (n := n) a) (padSpectrum b) < ε := by
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [Real.dist_eq]
  unfold padSpectrum
  split
  · exact h _
  · simpa only [sub_self, abs_zero]

private theorem rational_padded_mem_positiveBoundary
    (hCone : RessayreSufficiency r₁ r₂)
    {a : Fin r₁ → ℚ} {b : Fin r₂ → ℚ} {c : Fin (r₁ + r₂) → ℚ}
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i) (hc₀ : ∀ i, 0 ≤ c i)
    (hTrace : TraceCondition (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) (fun i ↦ (c i : ℝ)))
    (hTests : TwoBlockInequalities (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) (fun i ↦ (c i : ℝ))) :
    (padSpectrum (fun i ↦ (a i : ℝ)), padSpectrum (fun i ↦ (b i : ℝ)), fun i ↦ (c i : ℝ)) ∈
      positiveBoundary (r₁ + r₂) := by
  obtain ⟨d, L, M, N, hd, hL, hM, hN, eL, eM, eN⟩ :=
    exists_diagrams_of_rationalSpectra a b c ha hb hc ha₀ hb₀ hc₀
  have hScaledTrace := traceCondition_scale (d : ℝ) hTrace
  have hScaledTests := twoBlockInequalities_scale (Nat.cast_nonneg (α := ℝ) d) hTests
  rw [← eL, ← eM, ← eN] at hScaledTrace hScaledTests
  have hCoeff := coefficient_pos_of_twoBlockInequalities hCone hL hM hN hScaledTrace hScaledTests
  have hB := (coefficient_pos_iff_mem_positiveBoundary
    (hL.trans (Nat.le_add_right r₁ r₂)) (hM.trans (Nat.le_add_left r₂ r₁)) hN).mp hCoeff
  have hEq : Hive.realBoundary (Hive.shapeBoundary (r₁ + r₂) L M N) =
      ((d : ℝ) • (padSpectrum (fun i ↦ (a i : ℝ)), padSpectrum (fun i ↦ (b i : ℝ)),
        fun i ↦ (c i : ℝ)) : HiveBoundary (r₁ + r₂) ℝ) := by
    have hShape : Hive.realBoundary (Hive.shapeBoundary (r₁ + r₂) L M N) =
        (diagramSpectrum L, diagramSpectrum M, diagramSpectrum N) := by
      ext i <;> simp [Hive.realBoundary, Hive.shapeBoundary, diagramSpectrum]
    rw [hShape, ← padSpectrum_diagramSpectrum hL, ← padSpectrum_diagramSpectrum hM,
      eL, eM, eN, padSpectrum_mul, padSpectrum_mul]
    rfl
  rw [hEq] at hB
  have hPos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  simpa only [smul_smul, inv_mul_cancel₀ hPos.ne', one_smul] using
    smul_mem_positiveBoundary (inv_nonneg.mpr hPos.le) hB

/-- Every real decreasing nonnegative two-block list with trace and Horn
inequalities is a padded positive hive boundary under Ressayre sufficiency. -/
theorem padded_mem_positiveBoundary_of_twoBlockInequalities
    (hCone : RessayreSufficiency r₁ r₂)
    {a : Fin r₁ → ℝ} {b : Fin r₂ → ℝ} {c : Fin (r₁ + r₂) → ℝ}
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i) (hc₀ : ∀ i, 0 ≤ c i)
    (hTrace : TraceCondition a b c) (hTests : TwoBlockInequalities a b c) :
    (padSpectrum a, padSpectrum b, c) ∈ positiveBoundary (r₁ + r₂) := by
  rw [← (isClosed_positiveBoundary (r₁ + r₂)).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a', b', c', ⟨ha', hb', hc'⟩, ⟨ha₀', hb₀', hc₀'⟩, hTrace', hTests', hca, hcb, hcc⟩ :=
    exists_rational_twoBlock_close ha hb hc ha₀ hb₀ hc₀ hTrace hTests hε
  refine ⟨_, rational_padded_mem_positiveBoundary hCone ha' hb' hc' ha₀' hb₀' hc₀' hTrace' hTests', ?_⟩
  rw [dist_comm]
  simp only [Prod.dist_eq, max_lt_iff]
  exact ⟨padSpectrum_dist_lt hε hca, padSpectrum_dist_lt hε hcb,
    (dist_pi_lt_iff hε).mpr fun i ↦ (Real.dist_eq _ _).trans_lt (hcc i)⟩

private theorem antitone_of_adjacent {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ i j, j.val = i.val + 1 → f j ≤ f i) : Antitone f := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    exact h i.castSucc i.succ rfl

local notation "rk" => r₁ + r₂
local notation "horn" => fun a : HornBoundaryIndex r₁ r₂ rk ↦
  BoundaryConstraint.toSignedMap (hornBoundaryConstraint le_rfl a) (hornBoundaryFlip a)

/-- The finite padded Horn cone is contained in the positive hive boundary
cone, assuming only the sufficient bounded-length Horn implication. -/
theorem hornHalfspace_subset_positiveBoundary (hCone : RessayreSufficiency r₁ r₂) :
    halfspaceCone (horn) ⊆ positiveBoundary rk := by
  intro v hv
  let hL := Nat.le_add_right r₁ r₂
  let hR := Nat.le_add_left r₂ r₁
  let a : Fin r₁ → ℝ := fun i ↦ v.1 (Fin.castLE hL i)
  let b : Fin r₂ → ℝ := fun i ↦ v.2.1 (Fin.castLE hR i)
  let c := v.2.2
  have hNonnegative (role : Role) (i : Fin rk) : 0 ≤ boundaryRow role i v :=
    hv (.inl (role, i))
  have hAnti (role : Role) : Antitone (fun i : Fin rk ↦ boundaryRow role i v) := by
    apply antitone_of_adjacent
    intro i j hij
    exact sub_nonneg.mp (hv (.inr (.inl (role, ⟨(i, j), hij⟩))))
  have hPadL : padSpectrum (n := rk) a = v.1 := by
    funext i
    unfold padSpectrum
    split
    · rfl
    · rename_i hi
      have hneg : 0 ≤ -(boundaryRow .left i v) :=
        hv (.inr (.inr (.inl (.inl ⟨i, Nat.le_of_not_gt hi⟩))))
      exact le_antisymm (hNonnegative .left i) (nonpos_of_neg_nonneg hneg)
  have hPadR : padSpectrum (n := rk) b = v.2.1 := by
    funext i
    unfold padSpectrum
    split
    · rfl
    · rename_i hi
      have hneg : 0 ≤ -(boundaryRow .right i v) :=
        hv (.inr (.inr (.inl (.inr ⟨i, Nat.le_of_not_gt hi⟩))))
      exact le_antisymm (hNonnegative .right i) (nonpos_of_neg_nonneg hneg)
  have hTest (t : HornRowTest r₁ r₂) :
      (∑ i ∈ t.left, a i) + (∑ j ∈ t.right, b j) ≤ ∑ k ∈ t.output, c k := by
    have ht : 0 ≤ (t.boundaryConstraint (le_rfl : rk ≤ rk)).toLinearMap v :=
      hv (.inr (.inr (.inr (.inl t))))
    rw [HornRowTest.toLinearMap_boundaryConstraint, sub_nonneg] at ht
    exact ht
  have hTrace : TraceCondition a b c := by
    apply le_antisymm (hTest (HornRowTest.full r₁ r₂))
    have hReverse : 0 ≤ -(((HornRowTest.full r₁ r₂).boundaryConstraint (le_rfl : rk ≤ rk)).toLinearMap v) :=
      hv (.inr (.inr (.inr (.inr ()))))
    rw [HornRowTest.toLinearMap_boundaryConstraint, neg_nonneg, sub_nonpos] at hReverse
    exact hReverse
  have hB := padded_mem_positiveBoundary_of_twoBlockInequalities hCone
    (fun i j hij ↦ hAnti .left (show Fin.castLE hL i ≤ Fin.castLE hL j from hij))
    (fun i j hij ↦ hAnti .right (show Fin.castLE hR i ≤ Fin.castLE hR j from hij))
    (hAnti .output) (fun i ↦ hNonnegative .left (Fin.castLE hL i))
    (fun j ↦ hNonnegative .right (Fin.castLE hR j)) (hNonnegative .output) hTrace
    (fun I J H hCard hCoeff ↦ hTest ⟨I, J, H, hCard, hCoeff⟩)
  change (padSpectrum a, padSpectrum b, c) ∈ positiveBoundary rk at hB
  rw [hPadL, hPadR] at hB
  exact hB

/-- The real active-face dimension of the finite Horn cone is at most the
dimension of the local positive hive-boundary directions at the same point. -/
theorem finrank_hornFace_le_hiveDirections (hCone : RessayreSufficiency r₁ r₂)
    {v : HiveBoundary rk ℝ} (hv : v ∈ halfspaceCone (horn)) :
    Module.finrank ℝ (Submodule.span ℝ (activeFace (horn) v)) ≤
      Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections (positiveBoundary rk) v)) := by
  rw [span_activeFace_eq_activeKernel _ hv]
  have hIn := hornHalfspace_subset_positiveBoundary hCone
  have hSub : twoSidedDirections (halfspaceCone (horn)) v ⊆ twoSidedDirections (positiveBoundary rk) v := by
    rintro x ⟨t, ht, hPlus, hMinus⟩
    exact ⟨t, ht, hIn hPlus, hIn hMinus⟩
  rw [twoSidedDirections_halfspaceCone _ hv] at hSub
  apply Submodule.finrank_mono
  intro x hx
  exact Submodule.subset_span (hSub hx)

end QtSelection.Geometry.RowPolynomials
