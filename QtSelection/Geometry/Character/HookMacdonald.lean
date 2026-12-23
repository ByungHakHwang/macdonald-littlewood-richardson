import QtSelection.Geometry.Character.ModifiedPlethysticSwap
import QtSelection.Geometry.Character.ColumnMacdonald
import QtSelection.Geometry.Column.LengthThreeClassification

/-!
# The modified Macdonald power-sum character of the hook `(2,1)`
-/

noncomputable section

open scoped TauCeti.DominanceOrder

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald QtSelection.Geometry.Column PartitionDivision.Macdonald
  MvPolynomial YoungDiagram

/-- The partition indexing the actual length-three hook. -/
abbrev lengthThreeHookPartition : Nat.Partition 3 := TauCeti.Nat.Partition.singletonSecondRow 1

private abbrev threeOnes : Nat.Partition 3 := TauCeti.Nat.Partition.ones 3
private abbrev threeRow : Nat.Partition 3 := Nat.Partition.indiscrete 3

@[simp] theorem lengthThreeHookPartition_parts : lengthThreeHookPartition.parts = {2, 1} := by decide
private theorem threeOnes_parts : threeOnes.parts = {1, 1, 1} := by decide
private theorem threeRow_parts : threeRow.parts = {3} := by decide

private theorem sort_hook_parts : lengthThreeHookPartition.parts.sort (· ≥ ·) = [2, 1] :=
  TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1

private theorem sort_threeOnes_parts : threeOnes.parts.sort (· ≥ ·) = [1, 1, 1] := by
  rw [threeOnes_parts]
  change (1 ::ₘ 1 ::ₘ ({1} : Multiset ℕ)).sort (· ≥ ·) = _
  rw [Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

@[simp] theorem ofPartition_lengthThreeHookPartition :
    ofPartition lengthThreeHookPartition = lengthThreeHookDiagram := by
  apply YoungDiagram.ext
  change YoungDiagram.cellsOfRowLens (lengthThreeHookPartition.parts.sort (· ≥ ·)) = _
  rw [sort_hook_parts]
  decide

/-- Reading the partition of the hook diagram gives the size-three index. -/
theorem lengthThreeHookDiagram_toPartition (h : lengthThreeHookDiagram.card = 3) :
    lengthThreeHookDiagram.toPartition h = lengthThreeHookPartition := by
  apply ofPartition_injective
  rw [ofPartition_toPartition, ofPartition_lengthThreeHookPartition]

@[simp] theorem lengthThreeHookPartition_conjugate :
    lengthThreeHookPartition.conjugate = lengthThreeHookPartition := by
  apply ofPartition_injective
  rw [ofPartition_conjugate, ofPartition_lengthThreeHookPartition]
  apply YoungDiagram.ext
  decide

private theorem list_sum_three (l : List ℕ) (hs : l.sum = 3) (hp : ∀ r ∈ l, 0 < r) :
    (l : Multiset ℕ) = {3} ∨ (l : Multiset ℕ) = {2, 1} ∨
      (l : Multiset ℕ) = {1, 1, 1} := by
  rcases l with _ | ⟨a, l⟩
  · simp at hs
  have ha := hp a (by simp)
  rcases l with _ | ⟨b, l⟩
  · left
    have he : a = 3 := by simpa using hs
    subst a
    rfl
  have hb := hp b (by simp)
  rcases l with _ | ⟨c, l⟩
  · right; left
    have hab : a + b = 3 := by simpa using hs
    have h : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Multiset.cons_swap 1 2 0
  have hc := hp c (by simp)
  have habc : a + (b + (c + l.sum)) = 3 := hs
  have he : a = 1 ∧ b = 1 ∧ c = 1 ∧ l.sum = 0 := by omega
  obtain ⟨rfl, rfl, rfl, hl⟩ := he
  have hl' : l = [] := by
    rcases l with _ | ⟨r, l⟩
    · rfl
    · have hr := hp r (by simp)
      change r + l.sum = 0 at hl
      omega
  subst l
  exact Or.inr (Or.inr rfl)

/-- The three cycle shapes in size three. -/
theorem partition_three_parts (ρ : Nat.Partition 3) :
    ρ.parts = {3} ∨ ρ.parts = {2, 1} ∨ ρ.parts = {1, 1, 1} := by
  have hs : ρ.parts.toList.sum = 3 := by simpa using ρ.parts_sum
  simpa using list_sum_three ρ.parts.toList hs (fun r hr ↦ ρ.parts_pos (by simpa using hr))

private theorem partition_three_cases (ρ : Nat.Partition 3) :
    ρ = threeRow ∨ ρ = lengthThreeHookPartition ∨ ρ = threeOnes := by
  rcases partition_three_parts ρ with h | h | h
  · exact Or.inl (Nat.Partition.ext (h.trans threeRow_parts.symm))
  · exact Or.inr (Or.inl (Nat.Partition.ext (h.trans lengthThreeHookPartition_parts.symm)))
  · exact Or.inr (Or.inr (Nat.Partition.ext (h.trans threeOnes_parts.symm)))

private theorem threeOnes_le : threeOnes ≤ lengthThreeHookPartition := by
  change TauCeti.Dominates lengthThreeHookPartition threeOnes
  rw [TauCeti.dominates_iff_forall_fin, sort_hook_parts, sort_threeOnes_parts]
  decide

/-- The graded trace with a constant trivial line, two standard summands in
weights `u` and `v`, and a sign line in weight `u*v`. -/
def lengthThreeHookTrace (u v : QTField) (ρ : Nat.Partition 3) : QTField :=
  1 + (u + v) * ((ρ.parts.count 1 : QTField) - 1) + u * v * columnCycleSign ρ

private abbrev a (u v : QTField) := frobeniusCoefficients (lengthThreeHookTrace u v)

private theorem sum_three (f : Nat.Partition 3 → QTField) :
    ∑ p, f p = f threeRow + f lengthThreeHookPartition + f threeOnes := by
  classical
  have hU : (Finset.univ : Finset (Nat.Partition 3)) = {threeRow, lengthThreeHookPartition, threeOnes} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact partition_three_cases p
  rw [hU, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ac_rfl
  · exact (by decide : lengthThreeHookPartition ∉ ({threeOnes} : Finset (Nat.Partition 3)))
  · exact (by decide : threeRow ∉ ({lengthThreeHookPartition, threeOnes} : Finset (Nat.Partition 3)))

private theorem Z_threeRow : partitionZ threeRow = 3 := by decide
private theorem Z_hook : partitionZ lengthThreeHookPartition = 2 := by decide
private theorem Z_threeOnes : partitionZ threeOnes = 6 := by decide

private theorem a_threeRow (u v : QTField) : a u v threeRow = (1 - (u + v) + u * v) / 3 := by
  simp [a, frobeniusCoefficients, lengthThreeHookTrace, columnCycleSign, Z_threeRow]
  ring

private theorem a_hook (u v : QTField) :
    a u v lengthThreeHookPartition = (1 - u * v) / 2 := by
  simp [a, frobeniusCoefficients, lengthThreeHookTrace, columnCycleSign, Z_hook]
  ring

private theorem a_threeOnes (u v : QTField) :
    a u v threeOnes = (1 + 2 * (u + v) + u * v) / 6 := by
  simp [a, frobeniusCoefficients, lengthThreeHookTrace, columnCycleSign, Z_threeOnes]
  ring

private theorem sum_a (u v : QTField) : ∑ p, a u v p = 1 := by
  rw [sum_three, a_threeRow, a_hook, a_threeOnes]
  ring

private theorem sum_twist (u v z : QTField) :
    ∑ p, plethysticMultiplyWeight z p * a u v p = (1 - z) * (1 - u * z) * (1 - v * z) := by
  rw [sum_three]
  simp [a_threeRow, a_hook, a_threeOnes, plethysticMultiplyWeight]
  ring

private theorem sum_signed_twist (u v z : QTField) :
    ∑ p, plethysticCycleSign p * (plethysticMultiplyWeight z p * a u v p) =
      (1 - z) * (u - z) * (v - z) := by
  rw [sum_three]
  simp [a_threeRow, a_hook, a_threeOnes, plethysticMultiplyWeight, plethysticCycleSign]
  ring

private theorem coeff_psumPart_pure {N d : ℕ} (i : Fin N) (p : d.Partition) :
    (psumPart (Fin N) QTField p).coeff (Finsupp.single i d) = 1 := by
  classical
  let f : Unit → Fin N := fun _ ↦ i
  have hf : Function.Injective f := fun _ _ _ ↦ Subsingleton.elim _ _
  let k := killCompl (R := QTField) hf
  have hk (r : ℕ) (hr : 0 < r) : k (psum (Fin N) QTField r) = X () ^ r := by
    unfold psum
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_pow]
      have hi : i ∈ Set.range f := ⟨(), rfl⟩
      change killCompl hf (X i) ^ r = _
      rw [killCompl, aeval_X, dite_eq_left hi]
    · intro j _ hj
      rw [map_pow]
      have hnot : j ∉ Set.range f := by
        rintro ⟨b, hb⟩
        exact hj hb.symm
      change killCompl hf (X j) ^ r = _
      rw [killCompl, aeval_X, dite_eq_right hnot, zero_pow hr.ne']
    · simp
  have hprod (s : Multiset ℕ) (hs : ∀ r ∈ s, 0 < r) :
      k ((s.map (psum (Fin N) QTField)).prod) = X () ^ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
          hk r (hs r (Multiset.mem_cons_self _ _)), ih (fun l hl ↦ hs l (Multiset.mem_cons_of_mem hl)),
          Multiset.sum_cons, pow_add]
  have hp : k (psumPart (Fin N) QTField p) = X () ^ d := by
    rw [psumPart, hprod _ (fun _ hr ↦ p.parts_pos hr), p.parts_sum]
  have hco := coeff_killCompl (R := QTField) hf (p := psumPart (Fin N) QTField p)
    (s := Finsupp.single () d)
  change (k _).coeff _ = _ at hco
  rw [hp, Finsupp.mapDomain_single, coeff_single_X_pow] at hco
  simpa [f] using hco.symm

private theorem partitionIndex_row_coe {N : ℕ} (h : 0 < N) :
    partitionVectorFinsupp (partitionIndex N (Nat.Partition.indiscrete 3)) =
      Finsupp.single (⟨0,h⟩ : Fin N) 3 := by
  classical
  ext i
  rw [partitionVectorFinsupp_apply, partitionIndex, partitionVectorOfDiagram_apply,
    YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)]
  by_cases hi : i = ⟨0,h⟩
  · subst i
    simp
  · have hiz : i.val ≠ 0 := fun hz ↦ hi (Fin.ext hz)
    rw [Finsupp.single_eq_of_ne hi]
    cases hval : i.val with
    | zero => exact (hiz hval).elim
    | succ j => simp

private abbrev V (N : ℕ) := TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField 3

private def rowCoeff (N : ℕ) : V N →ₗ[QTField] QTField :=
  (MvPolynomial.lcoeff QTField (partitionVectorFinsupp (partitionIndex N threeRow))).comp
    (TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField 3).subtype

private theorem rowCoeff_eq_coord {N : ℕ} (h : 3 ≤ N) :
    rowCoeff N = (stableMonomialBasis QTField h).coord threeRow := by
  classical
  apply (stableMonomialBasis QTField h).ext
  intro p
  change ((stableMonomialBasis QTField h p : MvPolynomial (Fin N) QTField).coeff
    (partitionVectorFinsupp (partitionIndex N threeRow))) = _
  rw [coe_stableMonomialBasis, coeff_msymmVec_partitionVectorFinsupp,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases he : threeRow = p
  · subst p
    simp
  · have he' := (partitionIndex_injective h).ne he
    simp [he', Ne.symm he]

private theorem mem_lower_hook_of_rowCoeff_eq_zero {N : ℕ} (h : 3 ≤ N) (x : V N)
    (hx : rowCoeff N x = 0) :
    x ∈ Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic lengthThreeHookPartition) := by
  rw [rowCoeff_eq_coord h] at hx
  apply (stableMonomialBasis QTField h).mem_span_image.mpr
  intro p hp
  rcases partition_three_cases p with rfl | rfl | rfl
  · exact ((Finsupp.mem_support_iff.mp hp) hx).elim
  · exact Set.mem_Iic.mpr le_rfl
  · exact Set.mem_Iic.mpr threeOnes_le

private theorem rowCoeff_genericPowerSumBasis {N : ℕ} (h : 3 ≤ N) (ρ : Nat.Partition 3) :
    rowCoeff N (genericPowerSumBasis N 3 h ρ) = 1 := by
  have hN : 0 < N := by omega
  rw [genericPowerSumBasis_apply]
  change (psumPart (Fin N) QTField ρ).coeff (partitionVectorFinsupp (partitionIndex N threeRow)) = 1
  rw [partitionIndex_row_coe hN]
  exact coeff_psumPart_pure ⟨0, hN⟩ ρ

private theorem rowCoeff_eq_sum_repr {N : ℕ} (h : 3 ≤ N) (x : V N) :
    rowCoeff N x = ∑ p, (genericPowerSumBasis N 3 h).repr x p := by
  conv_lhs => rw [← (genericPowerSumBasis N 3 h).sum_repr x]
  simp only [map_sum, map_smul, rowCoeff_genericPowerSumBasis, smul_eq_mul, mul_one]

/-- The hook modified Macdonald power-sum coordinates agree with the
Frobenius coefficients of its six-dimensional weighted character. -/
theorem modifiedMacdonaldCoords_lengthThreeHook_eq_frobenius {N : ℕ} (h : 3 ≤ N) (ρ : Nat.Partition 3) :
    modifiedMacdonaldCoords h lengthThreeHookPartition ρ =
      frobeniusCoefficients (lengthThreeHookTrace qParameter tParameter⁻¹) ρ := by
  let v := a qParameter tParameter⁻¹
  have he : v = modifiedMacdonaldCoords h lengthThreeHookPartition := by
    apply eq_modifiedMacdonaldCoords_of_two_lower_spans h lengthThreeHookPartition v (sum_a _ _)
    · apply mem_lower_hook_of_rowCoeff_eq_zero h
      rw [rowCoeff_eq_sum_repr h]
      simp only [repr_plethysticMultiplyVector, v]
      rw [sum_twist, inv_mul_cancel₀ tParameter_ne_zero, sub_self, mul_zero]
    · rw [lengthThreeHookPartition_conjugate, genericOmega_plethysticMultiplyVector_t]
      apply mem_lower_hook_of_rowCoeff_eq_zero h
      rw [rowCoeff_eq_sum_repr h]
      simp only [repr_classicalOmega, repr_plethysticMultiplyVector, v]
      rw [sum_signed_twist, sub_self, mul_zero, zero_mul]
  exact (congrFun he ρ).symm

end QtSelection.Geometry.Character
