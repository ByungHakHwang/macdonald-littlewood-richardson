import QtSelection.LR.Hive.Bridge.Schur

/-!
# Computing Littlewood–Richardson coefficients in rank three

The three boundary words determine nine hive labels. The nine rhombi bound the
remaining label by six lower bounds and three upper bounds.
-/

namespace QtSelection.LR

namespace Hive

private def total (a : Fin 3 → ℤ) : ℤ := a 0 + a 1 + a 2

private def lower (b : HiveBoundary 3 ℤ) : ℤ :=
  let (a, c, d) := b
  max (max (d 0 + a 1) (d 0 + d 1 - c 1))
    (max (max (a 0 + d 1) (a 0 + a 1 + c 1))
      (max (total a + c 0 - a 1) (total a + c 0 + c 1 - d 1)))

private def upper (b : HiveBoundary 3 ℤ) : ℤ :=
  let (a, c, d) := b
  min (min (a 0 + a 1 + c 0) (d 0 + d 1 + total a + c 0 + c 1 - total d)) (a 0 + d 0)

private def rankThreeLabels (b : HiveBoundary 3 ℤ) (x : ℤ) (p : Vertex 3) : ℤ :=
  let (a, c, d) := b
  match p.val.1.val, p.val.2.val with
  | 0, 0 => 0
  | 0, 1 => a 0
  | 0, 2 => a 0 + a 1
  | 0, 3 => total a
  | 1, 1 => d 0
  | 1, 2 => x
  | 1, 3 => total a + c 0
  | 2, 2 => d 0 + d 1
  | 2, 3 => total a + c 0 + c 1
  | _, _ => total d

private theorem rankThreeLabels_rhombusConcave (b : HiveBoundary 3 ℤ) (x : ℤ) :
    RhombusConcave (rankThreeLabels b x) ↔ lower b ≤ x ∧ x ≤ upper b := by
  rcases b with ⟨a, c, d⟩
  simp only [lower, upper, max_le_iff, le_min_iff, RhombusConcave]
  constructor
  · rintro ⟨hD, hV, hH⟩
    have d₁ := hD 0 1 (by decide) (by decide)
    have d₂ := hD 0 2 (by decide) (by decide)
    have d₃ := hD 1 2 (by decide) (by decide)
    have v₁ := hV 0 1 (by decide) (by decide)
    have v₂ := hV 0 2 (by decide) (by decide)
    have v₃ := hV 1 2 (by decide) (by decide)
    have h₁ := hH 0 0 (by decide) (by decide)
    have h₂ := hH 0 1 (by decide) (by decide)
    have h₃ := hH 1 1 (by decide) (by decide)
    simp only [rankThreeLabels, Vertex.chart] at d₁ d₂ d₃ v₁ v₂ v₃ h₁ h₂ h₃
    exact ⟨⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩,
      ⟨⟨by omega, by omega⟩, by omega⟩⟩
  · rintro ⟨⟨⟨d₁, d₃⟩, ⟨⟨v₁, v₂⟩, ⟨h₂, h₃⟩⟩⟩, ⟨⟨d₂, v₃⟩, h₁⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j i hji hi
      have h : j = 0 ∧ i = 1 ∨ j = 0 ∧ i = 2 ∨ j = 1 ∧ i = 2 := by omega
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [rankThreeLabels, Vertex.chart] <;> omega
    · intro j i hji hi
      have h : j = 0 ∧ i = 1 ∨ j = 0 ∧ i = 2 ∨ j = 1 ∧ i = 2 := by omega
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [rankThreeLabels, Vertex.chart] <;> omega
    · intro j i hji hi
      have h : j = 0 ∧ i = 0 ∨ j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 1 := by omega
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [rankThreeLabels, Vertex.chart] <;> omega

private theorem rankThreeLabels_boundary (b : HiveBoundary 3 ℤ) (x : ℤ)
    (hTrace : total b.1 + total b.2.1 = total b.2.2) :
    Hive.boundaryMap (rankThreeLabels b x) = b := by
  rcases b with ⟨a, c, d⟩
  simp only [total] at hTrace
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [Hive.boundaryMap, rankThreeLabels, Vertex.left, total]
  · apply Prod.ext
    · funext i
      fin_cases i <;> simp [Hive.boundaryMap, rankThreeLabels, Vertex.right, Fin.last, total]
      omega
    · funext i
      fin_cases i <;> simp [Hive.boundaryMap, rankThreeLabels, Vertex.diagonal, total]

local notation "v[" j "," i "]" => Vertex.chart 3 j i (by decide) (by decide)

private theorem rankThreeLabels_recover (b : HiveBoundary 3 ℤ) (h : Fibre b) :
    h.val.val = rankThreeLabels b (h.val.val v[1, 2]) := by
  have hl (i : Fin 3) :
      h.val.val (Vertex.left 3 i.succ) - h.val.val (Vertex.left 3 i.castSucc) = b.1 i :=
    (Hive.boundary_left h.val i).symm.trans (congrArg (fun b' => b'.1 i) h.property)
  have hr (i : Fin 3) :
      h.val.val (Vertex.right 3 i.succ) - h.val.val (Vertex.right 3 i.castSucc) = b.2.1 i :=
    (Hive.boundary_right h.val i).symm.trans (congrArg (fun b' => b'.2.1 i) h.property)
  have hd (i : Fin 3) :
      h.val.val (Vertex.diagonal 3 i.succ) - h.val.val (Vertex.diagonal 3 i.castSucc) = b.2.2 i :=
    (Hive.boundary_diagonal h.val i).symm.trans (congrArg (fun b' => b'.2.2 i) h.property)
  have l₀ : h.val.val v[0, 0] = 0 := h.val.apply_origin
  have l₁ : h.val.val v[0, 1] - h.val.val v[0, 0] = b.1 0 := hl 0
  have l₂ : h.val.val v[0, 2] - h.val.val v[0, 1] = b.1 1 := hl 1
  have l₃ : h.val.val v[0, 3] - h.val.val v[0, 2] = b.1 2 := hl 2
  have r₁ : h.val.val v[1, 3] - h.val.val v[0, 3] = b.2.1 0 := hr 0
  have r₂ : h.val.val v[2, 3] - h.val.val v[1, 3] = b.2.1 1 := hr 1
  have d₁ : h.val.val v[1, 1] - h.val.val v[0, 0] = b.2.2 0 := hd 0
  have d₂ : h.val.val v[2, 2] - h.val.val v[1, 1] = b.2.2 1 := hd 1
  have d₃ : h.val.val v[3, 3] - h.val.val v[2, 2] = b.2.2 2 := hd 2
  funext ⟨⟨j, i⟩, hj⟩
  change j.val ≤ i.val at hj
  fin_cases j <;> fin_cases i <;> simp at hj
  · exact l₀
  · change h.val.val v[0, 1] = b.1 0
    omega
  · change h.val.val v[0, 2] = b.1 0 + b.1 1
    omega
  · change h.val.val v[0, 3] = b.1 0 + b.1 1 + b.1 2
    omega
  · change h.val.val v[1, 1] = b.2.2 0
    omega
  · rfl
  · change h.val.val v[1, 3] = b.1 0 + b.1 1 + b.1 2 + b.2.1 0
    omega
  · change h.val.val v[2, 2] = b.2.2 0 + b.2.2 1
    omega
  · change h.val.val v[2, 3] = b.1 0 + b.1 1 + b.1 2 + b.2.1 0 + b.2.1 1
    omega
  · change h.val.val v[3, 3] = b.2.2 0 + b.2.2 1 + b.2.2 2
    omega

private def rankThreeFibreEquiv (b : HiveBoundary 3 ℤ)
    (hTrace : total b.1 + total b.2.1 = total b.2.2) :
    Fibre b ≃ ↥(Finset.Icc (lower b) (upper b)) where
  toFun h := ⟨h.val.val v[1, 2], Finset.mem_Icc.mpr <|
    (rankThreeLabels_rhombusConcave _ _).mp (rankThreeLabels_recover b h ▸ h.val.rhombusConcave)⟩
  invFun x := ⟨⟨rankThreeLabels b x, rfl,
    (rankThreeLabels_rhombusConcave _ _).mpr (Finset.mem_Icc.mp x.property)⟩,
    rankThreeLabels_boundary b x hTrace⟩
  left_inv h := Subtype.ext (Subtype.ext (rankThreeLabels_recover b h).symm)
  right_inv x := Subtype.ext rfl

private def rankThreeBoundaryCount (b : HiveBoundary 3 ℤ) : ℕ :=
  if total b.1 + total b.2.1 = total b.2.2 then (upper b + 1 - lower b).toNat else 0

private theorem rankThreeBoundaryCount_eq (b : HiveBoundary 3 ℤ) :
    rankThreeBoundaryCount b = count b := by
  unfold rankThreeBoundaryCount
  split_ifs with hTrace
  · rw [count_eq_natCard, Nat.card_congr (rankThreeFibreEquiv b hTrace),
      Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
  · have : IsEmpty (Fibre b) := ⟨fun h => hTrace (by
      simpa only [h.property, Fin.sum_univ_three, total] using h.val.boundary_trace)⟩
    rw [count_eq_natCard, Nat.card_of_isEmpty]

end Hive

/-- Compute the rank-three Littlewood–Richardson coefficient from the three
zero-padded row lengths. -/
def rankThreeComputeCoefficientRows (lam mu nu : Fin 3 → ℕ) : ℕ :=
  Hive.rankThreeBoundaryCount (fun i => lam i, fun i => mu i, fun i => nu i)

/-- Compute the rank-three Littlewood–Richardson coefficient of three diagrams. -/
def rankThreeComputeCoefficient (lam mu nu : YoungDiagram) : ℕ :=
  rankThreeComputeCoefficientRows (fun i => lam.rowLen i) (fun i => mu.rowLen i)
    (fun i => nu.rowLen i)

/-- The executable rank-three coefficient agrees with the tableau coefficient
when all three diagrams fit in three rows. -/
theorem rankThreeComputeCoefficient_eq (lam mu nu : YoungDiagram)
    (hLam : lam.colLen 0 ≤ 3) (hMu : mu.colLen 0 ≤ 3) (hNu : nu.colLen 0 ≤ 3) :
    rankThreeComputeCoefficient lam mu nu = coefficient lam mu nu := by
  rw [rankThreeComputeCoefficient, rankThreeComputeCoefficientRows, Hive.rankThreeBoundaryCount_eq]
  exact (coefficient_eq_hive_count hLam hMu hNu).symm

end QtSelection.LR
