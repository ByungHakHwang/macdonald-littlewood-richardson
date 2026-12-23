import QtSelection.ContentRule.GeneratorRelations
import QtSelection.ContentRule.GraphPoints
import QtSelection.ContentRule.PoleComparison
import QtSelection.ContentRule.RowGenerators
import QtSelection.ContentRule.SecondOrder
import QtSelection.ContentRule.WedgeSplitting

/-!
# The second derivative at two tangent vectors

Two tangent vectors of the union graph at the monomial point of a triple with coefficient one lift
to a point over `ℂ[e₁, e₂] / (e₁ ^ 2, e₂ ^ 2)`. The terms at `e₁ e₂` of its generators determine
the second derivative of the coefficients of the splitting of the variables. We compute them from
the action of `y` for the degree `j` and from the trace of `y` for the degree `j + 1`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset MvPolynomial Geometry Geometry.Replication Geometry.HamiltonianFlow
  Geometry.MonomialChart.Atlas Geometry.RowPolynomials

variable {d N : ℕ} {T : DiagramTriple} {τ : SplitIndex d → ℤ} {L j k : ℕ} {z w : Role × Fin N → ℂ}

private theorem ideal_cast {S : Type} [CommRing S] {n m : ℕ} (h : n = m)
    (F : AffineFamily Geometry.QuadraticChart.PlaneVar S n) : (h ▸ F).ideal = F.ideal := by
  subst h; rfl

/-- For a point of the union graph, the minors of elements of the ideal of the output split into
products of elements of the ideals of the inputs. -/
theorem IsGraphPoint.splitDet_mem {S : Type} [CommRing S] [Algebra ℂ S]
    {I : Role → Ideal (MvPolynomial (Fin 2) S)} (hI : IsGraphPoint S T I) {m : ℕ}
    (g : Fin (d + d) → Polynomial (Polynomial S))
    (hg : ∀ i, g i ∈ rowIdeal ((I .output).map (namedPlaneEquiv S).toRingHom))
    (hdeg : ∀ i, (g i).degree < m) :
    splitDet m g ∈ wedgeIdeal d (rowIdeal ((I .left).map (namedPlaneEquiv S).toRingHom))
      (rowIdeal ((I .right).map (namedPlaneEquiv S).toRingHom)) := by
  obtain ⟨h, E, hE, hx⟩ := hI.point
  have h' (r) : (toNamedPlaneFamily (E r)).ideal = (I r).map (namedPlaneEquiv S).toRingHom := by
    rw [← hE r]; rfl
  rw [← h' .left, ← h' .right]
  refine splitDet_mem_wedgeIdeal_of_image hx (fun i ↦ ?_) hdeg
  exact (congrArg (g i ∈ rowIdeal ·) ((ideal_cast h _).trans (h' .output))).mpr (hg i)

/-- The terms of a lifted point at `e₁ e₂` determine the second derivative of the coefficients of
the splitting. -/
theorem sum_secondCoeff_add_mixedValue (hτ : IsNearSplit τ) (hk : 1 ≤ k)
    (hWeight : splitWeight T τ = k - j) {I : Role → Ideal (MvPolynomial (Fin 2) BiDual)}
    {H : Role → ℕ → MvPolynomial (Fin 2) ℂ} (hI : IsGraphPoint BiDual T I)
    (hLift : ∀ r, IsRowLift (T.diagram r) N L j k (extendRow z r) (extendRow w r) (I r) (H r)) :
    ∑ p, roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) *
      secondCoeff (T.diagram p.1) L j k (extendRow z p.1) (extendRow w p.1) (H p.1)
        (raisedIndex τ p) + mixedValue L τ z w = 0 :=
  sum_secondCoeff_add_mixedValue_of_relations hτ hk hWeight hLift <|
    eventually_hasSplitRelations hI hLift fun _ ↦ hI.splitDet_mem (S := BiDual)

private theorem raisedIndex_nonneg_or (hτ : IsNearSplit τ) (p : SplitIndex d) :
    0 ≤ raisedIndex τ p ∨ splitValue (moveExponent τ p 1) = 0 := by
  have h₀ := hτ.nonneg p
  have h₁ : moveExponent τ p 1 p = τ p + roleSign p.1 := by simp [moveExponent]
  by_cases h : 0 ≤ moveExponent τ p 1 p
  · exact .inl (le_min h₀ h)
  · refine .inr ?_
    obtain ⟨r, q⟩ := p
    cases r
    · exact absurd (h₁ ▸ add_nonneg h₀ (by simp [roleSign])) h
    · exact absurd (h₁ ▸ add_nonneg h₀ (by simp [roleSign])) h
    · have h₂ : exponentSchur (d := d + d) (fun q' ↦ moveExponent τ ⟨.output, q⟩ 1 ⟨.output, q'⟩) =
          0 := by
        rw [exponentSchur, ite_eq_right fun h' ↦ h (h' q)]
      simp [splitValue, h₂]

private theorem extendRow_natCast (z : Role × Fin N → ℂ) (r : Role) (i : Fin N) :
    extendRow z r (i : ℕ) = z (r, i) := by simp [extendRow]

/-- The second derivative at a vector `z` of a row space and a vector `w` of its annihilator, for
exponents of weight zero. -/
theorem mixedValue_of_splitWeight_zero (hOne : LR.coefficient T.left T.right T.output = 1)
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (hτ : IsNearSplit τ) (hWeight : splitWeight T τ = 0)
    (hj : 1 ≤ j) (hz : z ∈ rowSpace ℂ T (graphTangentSpace T) N L j)
    (hw : ∀ z' ∈ rowSpace ℂ T (graphTangentSpace T) N L j, rowBracket z' w = 0) :
    mixedValue L τ z w = -∑ p, roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) *
      ∑ h ∈ Icc (raisedIndex τ p - L) (raisedIndex τ p),
        rowDrop z p.1 h * extendRow w p.1 h := by
  obtain ⟨I, H, hI, hLift⟩ :=
    exists_isRowLift hOne (exists_isGraphPoint_biDual hOne) hN hj (.inl rfl) hz hw
  rw [← add_eq_zero_iff_eq_neg', ← sum_secondCoeff_add_mixedValue hτ hj
    (hWeight.trans (sub_self _).symm) hI hLift]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rcases raisedIndex_nonneg_or hτ p with h | h
  · rw [(hLift p.1).secondCoeff_eq hj (hN p.1) (hI.independent p.1) h]
    rfl
  · rw [h]
    simp

/-- The second derivative at a vector `z` of a row space and a vector `w` of the annihilator of the
next row space, for exponents of weight one. -/
theorem mixedValue_of_splitWeight_one (hOne : LR.coefficient T.left T.right T.output = 1)
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (hτ : IsNearSplit τ) (hWeight : splitWeight T τ = 1)
    (hRaised : ∀ (r : Role) (i : ℤ), ∑ p with p.1 = r ∧ raisedIndex τ p = i,
      splitValue (moveExponent τ p 1) =
        if 0 ≤ i then ((T.diagram r).rowLen i.toNat : ℚ) - (T.diagram r).rowLen (i.toNat + 1)
        else 0)
    (hz : z ∈ rowSpace ℂ T (graphTangentSpace T) N L j)
    (hw : ∀ z' ∈ rowSpace ℂ T (graphTangentSpace T) N L (j + 1), rowBracket z' w = 0) :
    mixedValue L τ z w = -∑ p : Role × Fin N, roleSign p.1 *
      (((T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + L + 1) : ℤ) - j) *
        rowDrop z p.1 (p.2 : ℕ) * w p := by
  obtain ⟨I, H, hI, hLift⟩ := exists_isRowLift hOne (exists_isGraphPoint_biDual hOne) hN
    (Nat.le_add_left 1 j) (.inr rfl) hz hw
  let g (r : Role) (i : ℤ) : ℂ :=
    secondCoeff (T.diagram r) L j (j + 1) (extendRow z r) (extendRow w r) (H r) i
  let m (r : Role) (i : ℕ) : ℤ := (T.diagram r).rowLen i - (T.diagram r).rowLen (i + 1)
  have h₂ : ∑ p : SplitIndex d, roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) *
      g p.1 (raisedIndex τ p) = ∑ r, (roleSign r : ℂ) * ∑ i ∈ range N, (m r i : ℂ) * g r i := by
    let A : Finset ℤ := univ.image (raisedIndex τ) ∪ (range N).image (↑)
    have hA : ∀ p ∈ (univ : Finset (SplitIndex d)), (p.1, raisedIndex τ p) ∈ univ ×ˢ A :=
      fun p _ ↦ mem_product.mpr
        ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ (mem_univ _))⟩
    rw [← sum_fiberwise_of_maps_to hA, sum_product]
    refine sum_congr rfl fun r _ ↦ ?_
    have h₀ (i : ℤ) : ∑ p : SplitIndex d with (p.1, raisedIndex τ p) = (r, i),
        roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) * g p.1 (raisedIndex τ p) =
          roleSign r * ((if 0 ≤ i then (m r i.toNat : ℂ) else 0) * g r i) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (hRaised r i)
      rw [Rat.cast_sum] at this
      calc _ = ∑ p : SplitIndex d with p.1 = r ∧ raisedIndex τ p = i,
            roleSign r * ((splitValue (moveExponent τ p 1) : ℂ) * g r i) := by
              refine sum_congr (by simp only [Prod.mk.injEq]) fun p hp ↦ ?_
              obtain ⟨rfl, rfl⟩ := (mem_filter.mp hp).2
              ring
        _ = _ := by
              rw [← mul_sum, ← sum_mul, this]
              split_ifs <;> simp [m]
    rw [sum_congr rfl fun i _ ↦ h₀ i, ← mul_sum]
    congr 1
    rw [← sum_subset (subset_union_right : (range N).image (↑) ⊆ A) fun i _ hi ↦ ?_,
      sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    · exact sum_congr rfl fun i _ ↦ by simp
    · split_ifs with h
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
        have hn : N ≤ n := by
          by_contra h'
          exact hi (mem_image_of_mem _ (mem_range.mpr (not_le.mp h')))
        have h0 (n : ℕ) (hn : N ≤ n) : (T.diagram r).rowLen n = 0 := by
          by_contra h
          have := YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))
          have := hN r
          omega
        simp [m, h0 n hn, h0 (n + 1) (by omega)]
      · exact zero_mul _
  have h₃ := congrArg (fun x : BiDual ↦ x.snd.snd) hI.trace_mul_X_one
  simp only [TrivSqZeroExt.snd_add] at h₃
  rw [(hLift .output).trace_mul_X_one (hN .output) (hI.independent .output) (hI.span .output),
    (hLift .left).trace_mul_X_one (hN .left) (hI.independent .left) (hI.span .left),
    (hLift .right).trace_mul_X_one (hN .right) (hI.independent .right) (hI.span .right)] at h₃
  have h₄ := sum_secondCoeff_add_mixedValue hτ (Nat.le_add_left 1 j)
    (hWeight.trans (by push_cast; ring)) hI hLift
  have h₅ : ∑ p : SplitIndex d, roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) *
      g p.1 (raisedIndex τ p) + mixedValue L τ z w = 0 := h₄
  rw [h₂] at h₅
  have h₆ (f : Role → ℂ) : ∑ r, f r = f .left + (f .right + f .output) := by
    change ∑ r ∈ Role.all, f r = _
    simp [Role.all]
  rw [Fintype.sum_prod_type, h₆]
  rw [h₆] at h₅
  simp only [sum_range] at h₃ h₅
  simp only [sum_sub_distrib] at h₃
  simp only [roleSign, rowDrop, ← extendRow_natCast w] at h₅ ⊢
  push_cast at h₃ h₅ ⊢
  simp only [one_mul, neg_mul, sum_neg_distrib, m, g] at h₃ h₅ ⊢
  push_cast at h₃ h₅ ⊢
  linear_combination h₅ + h₃

end QtSelection.ContentRule
