import QtSelection.ContentRule.SplitValues

/-!
# The operators on the vectors on the rows

The form `rowBracket` is nondegenerate, so a space of vectors on the rows is determined by its
annihilator. We compute the form on the values of `rawOperator`, and we show which conditions on
the second derivative `mixedValue` imply that this operator maps a vector of a space into the space
or multiplies it by a scalar modulo the space. The last theorem bounds the rank of a bilinear form
on `X × Y` by the dimension of `X ⊓ Y`, if there are operators that act on filtrations by scalars
and are adjoint to each other.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset Module

variable {d N : ℕ}

section Bracket

private theorem extendRow_natCast (z : Role × Fin N → ℂ) (r : Role) (i : Fin N) :
    extendRow z r (i : ℕ) = z (r, i) := by
  simp [extendRow]

private theorem extendRow_add (z z' : Role × Fin N → ℂ) (r : Role) (i : ℤ) :
    extendRow (z + z') r i = extendRow z r i + extendRow z' r i := by
  unfold extendRow
  split_ifs <;> simp

private theorem extendRow_smul (c : ℂ) (z : Role × Fin N → ℂ) (r : Role) (i : ℤ) :
    extendRow (c • z) r i = c * extendRow z r i := by
  unfold extendRow
  split_ifs <;> simp

private theorem rowDrop_add (z z' : Role × Fin N → ℂ) (r : Role) (i : ℤ) :
    rowDrop (z + z') r i = rowDrop z r i + rowDrop z' r i := by
  simp only [rowDrop, extendRow_add]; ring

private theorem rowDrop_smul (c : ℂ) (z : Role × Fin N → ℂ) (r : Role) (i : ℤ) :
    rowDrop (c • z) r i = c * rowDrop z r i := by
  simp only [rowDrop, extendRow_smul]; ring

private theorem rowBracket_sub_smul (c : ℂ) (z z' w : Role × Fin N → ℂ) :
    rowBracket (z - c • z') w = rowBracket z w - c * rowBracket z' w := by
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [rowBracket, rowDrop_add, rowDrop_smul, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ ↦ by ring

/-- A vector is determined by the differences of consecutive values. -/
private theorem sum_rowDrop (z : Role × Fin N → ℂ) (r : Role) (m : Fin N) :
    ∑ i : Fin N with m ≤ i, rowDrop z r (i : ℕ) = z (r, m) := by
  let g : ℕ → ℂ := fun k ↦ extendRow z r k
  have h₁ : ∑ i : Fin N with m ≤ i, rowDrop z r (i : ℕ) =
      ∑ i ∈ Ico (m : ℕ) N, (g i - g (i + 1)) := by
    rw [sum_filter, show Ico (m : ℕ) N = {i ∈ range N | (m : ℕ) ≤ i} by ext; simp [and_comm],
      sum_filter, ← Fin.sum_univ_eq_sum_range fun i ↦ if (m : ℕ) ≤ i then g i - g (i + 1) else 0]
    exact sum_congr rfl fun i _ ↦ by simp [g, rowDrop]
  rw [h₁, sum_Ico_eq_sum_range]
  refine (sum_range_sub' (fun k ↦ g (m + k)) _).trans ?_
  have hN : g (m + (N - m)) = 0 := by
    rw [Nat.add_sub_cancel' m.2.le]; simp [g, extendRow]
  rw [hN, sub_zero]
  exact extendRow_natCast z r m

/-- The vector with given differences of consecutive values. -/
private theorem rowDrop_sum (t : Role × Fin N → ℂ) (r : Role) (i : Fin N) :
    rowDrop (fun p : Role × Fin N ↦ ∑ k : Fin N with p.2 ≤ k, t (p.1, k)) r (i : ℕ) =
      t (r, i) := by
  rw [rowDrop, extendRow_natCast, sub_eq_iff_eq_add]
  have h : (univ.filter fun k : Fin N ↦ i ≤ k) =
      insert i (univ.filter fun k : Fin N ↦ (i : ℕ) + 1 ≤ k) := by
    ext k; simp only [mem_filter_univ, mem_insert, Fin.ext_iff, Fin.le_def]; omega
  dsimp only
  rw [h, sum_insert (by simp)]
  congr 1
  by_cases hi : (i : ℕ) + 1 < N
  · exact (extendRow_natCast (fun p : Role × Fin N ↦ ∑ k : Fin N with p.2 ≤ k, t (p.1, k)) r
      ⟨i + 1, hi⟩).symm
  · rw [sum_eq_zero fun k hk ↦ absurd (mem_filter.mp hk).2 (by omega), extendRow, dite_eq_right]
    omega

private theorem roleSign_mul_self (r : Role) : (roleSign r : ℂ) * roleSign r = 1 := by
  cases r <;> simp [roleSign]

/-- Every linear functional is given by the form. -/
private theorem exists_rowBracket_eq (f : (Role × Fin N → ℂ) →ₗ[ℂ] ℂ) :
    ∃ w, ∀ z, rowBracket z w = f z := by
  let χ (p : Role × Fin N) : Role × Fin N → ℂ := fun q ↦ if q.1 = p.1 ∧ q.2 ≤ p.2 then 1 else 0
  refine ⟨fun p ↦ roleSign p.1 * f (χ p), fun z ↦ ?_⟩
  have hz : z = ∑ p, rowDrop z p.1 (p.2 : ℕ) • χ p := by
    ext ⟨r, m⟩
    rw [← sum_rowDrop z r m, Finset.sum_apply, Fintype.sum_prod_type,
      sum_eq_single r (fun r' _ h ↦ by simp [χ, h.symm]) (by simp), sum_filter]
    simp [χ]
  conv_rhs => rw [hz, map_sum]
  exact sum_congr rfl fun p _ ↦ by
    rw [map_smul, smul_eq_mul]
    linear_combination rowDrop z p.1 (p.2 : ℕ) * f (χ p) * roleSign_mul_self p.1

/-- A space of vectors on the rows is determined by its annihilator. -/
theorem mem_of_rowBracket_eq_zero {X : Submodule ℂ (Role × Fin N → ℂ)} {v : Role × Fin N → ℂ}
    (h : ∀ w : Role × Fin N → ℂ, (∀ z ∈ X, rowBracket z w = 0) → rowBracket v w = 0) : v ∈ X := by
  by_contra hv
  obtain ⟨f, hfv, hf⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨w, hw⟩ := exists_rowBracket_eq f
  exact hfv ((hw v).symm.trans (h w fun z hz ↦ (hw z).trans (hf hz)))

end Bracket

section Raw

variable {S : DiagramTriple} {L : ℕ} {τ : SplitIndex d → ℤ}

/-- The second derivative as a bilinear map. -/
private def mixedMap (L : ℕ) (τ : SplitIndex d → ℤ) :
    (Role × Fin N → ℂ) →ₗ[ℂ] (Role × Fin N → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (mixedValue L τ)
    (fun z z' w ↦ by
      simp only [mixedValue, extendRow_add, ← sum_add_distrib]
      exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring)
    (fun c z w ↦ by
      simp only [mixedValue, extendRow_smul, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring)
    (fun z w w' ↦ by
      simp only [mixedValue, extendRow_add, ← sum_add_distrib]
      exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring)
    fun c z w ↦ by
      simp only [mixedValue, extendRow_smul, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring

private theorem mixedValue_eq_sum (z w : Role × Fin N → ℂ) :
    mixedValue L τ z w = ∑ p, mixedValue L τ z (Pi.single p 1) * w p := by
  refine (LinearMap.pi_apply_eq_sum_univ (mixedMap L τ z) w).trans (sum_congr rfl fun p _ ↦ ?_)
  rw [smul_eq_mul, mul_comm]
  refine congrArg (mixedValue L τ z · * w p) (funext fun q ↦ ?_)
  simp [Pi.single_apply, eq_comm]

private theorem mixedValue_add_left (z z' w : Role × Fin N → ℂ) :
    mixedValue L τ (z + z') w = mixedValue L τ z w + mixedValue L τ z' w :=
  (mixedMap L τ).map_add₂ z z' w

private theorem mixedValue_smul_left (c : ℂ) (z w : Role × Fin N → ℂ) :
    mixedValue L τ (c • z) w = c * mixedValue L τ z w :=
  (mixedMap L τ).map_smul₂ c z w

/-- The operator is additive. -/
theorem rawOperator_add (z z' : Role × Fin N → ℂ) :
    rawOperator S L τ (z + z') = rawOperator S L τ z + rawOperator S L τ z' := by
  ext p
  simp only [rawOperator, Pi.add_apply, ← mul_add, ← sum_add_distrib, rowDrop_add,
    mixedValue_add_left]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by ring)

/-- The operator commutes with scalars. -/
theorem rawOperator_smul (c : ℂ) (z : Role × Fin N → ℂ) :
    rawOperator S L τ (c • z) = c • rawOperator S L τ z := by
  ext p
  simp only [rawOperator, Pi.smul_apply, smul_eq_mul, rowDrop_smul, mixedValue_smul_left, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The form on the values of the operator. -/
theorem rowBracket_rawOperator (z w : Role × Fin N → ℂ) :
    rowBracket (rawOperator S L τ z) w = ∑ p : Role × Fin N, roleSign p.1 *
      ((S.diagram p.1).rowLen p.2 - (S.diagram p.1).rowLen (p.2 + L + 1) : ℤ) *
        rowDrop z p.1 (p.2 : ℕ) * w p + mixedValue L τ z w := by
  rw [mixedValue_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have h := rowDrop_sum (fun q : Role × Fin N ↦ roleSign q.1 * (roleSign q.1 *
    ((S.diagram q.1).rowLen q.2 - (S.diagram q.1).rowLen (q.2 + L + 1) : ℤ) *
      rowDrop z q.1 (q.2 : ℕ) + mixedValue L τ z (Pi.single q 1))) p.1 p.2
  simp only [← mul_sum] at h
  rw [show rowDrop (rawOperator S L τ z) p.1 (p.2 : ℕ) = _ from h, ← mul_assoc,
    roleSign_mul_self, one_mul, add_mul]

/-- If the second derivative cancels the first sum in `rowBracket_rawOperator` up to the multiple
`j` of the form, the operator is the multiplication by `j` modulo the space. -/
theorem rawOperator_sub_mem {X : Submodule ℂ (Role × Fin N → ℂ)} {z : Role × Fin N → ℂ} (j : ℕ)
    (hMixed : ∀ w : Role × Fin N → ℂ, (∀ z' ∈ X, rowBracket z' w = 0) →
      mixedValue L τ z w = -∑ p : Role × Fin N, roleSign p.1 *
        (((S.diagram p.1).rowLen p.2 - (S.diagram p.1).rowLen (p.2 + L + 1) : ℤ) - j) *
          rowDrop z p.1 (p.2 : ℕ) * w p) :
    rawOperator S L τ z - (j : ℂ) • z ∈ X := by
  refine mem_of_rowBracket_eq_zero fun w hw ↦ ?_
  rw [rowBracket_sub_smul, rowBracket_rawOperator, hMixed w hw, rowBracket, mul_sum,
    ← sub_eq_add_neg, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_eq_zero fun p _ ↦ by ring

/-- A sum over an interval of integers as a sum over the rows. -/
private theorem sum_Icc_mul_extendRow (F : ℤ → ℂ) (w : Role × Fin N → ℂ) (r : Role) (a b : ℤ) :
    ∑ h ∈ Icc a b, F h * extendRow w r h =
      ∑ i ∈ univ.filter fun i : Fin N ↦ a ≤ (i : ℕ) ∧ ((i : ℕ) : ℤ) ≤ b,
        F (i : ℕ) * w (r, i) := by
  refine (sum_of_injOn (fun i : Fin N ↦ ((i : ℕ) : ℤ)) (fun i _ i' _ h ↦ ?_) (fun i hi ↦ ?_)
    (fun h hh h' ↦ ?_) fun i _ ↦ by rw [extendRow_natCast]).symm
  · exact Fin.ext (Int.ofNat_inj.mp h)
  · simpa using hi
  · rw [extendRow, dite_eq_right, mul_zero]
    rintro ⟨h₀, h₁⟩
    exact h' ⟨⟨h.toNat, h₁⟩, by simpa [h₀] using hh, by simp [h₀]⟩

/-- The sum of the values for the exponents in an interval is a difference of two row lengths. -/
private theorem sum_splitValue_eq_sub (hRaised : ∀ (r : Role) (i : ℤ),
      ∑ p with p.1 = r ∧ raisedIndex τ p = i, splitValue (moveExponent τ p 1) =
        if 0 ≤ i then ((S.diagram r).rowLen i.toNat : ℚ) - (S.diagram r).rowLen (i.toNat + 1)
        else 0) (r : Role) (i n : ℕ) :
    ∑ p with p.1 = r ∧ i ≤ raisedIndex τ p ∧ raisedIndex τ p < i + n,
      splitValue (moveExponent τ p 1) =
        ((S.diagram r).rowLen i : ℚ) - (S.diagram r).rowLen (i + n) := by
  induction n with
  | zero => rw [add_zero, sub_self]; exact sum_eq_zero fun p hp ↦ by simp at hp; omega
  | succ n ih =>
    have h := hRaised r (i + n : ℕ)
    rw [ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast] at h
    rw [← add_assoc, ← sub_add_sub_cancel _ ((S.diagram r).rowLen (i + n) : ℚ), ← h, ← ih]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    push_cast
    by_cases hp : p.1 = r
    · simp only [hp, true_and]
      split_ifs <;> first | omega | simp
    · simp [hp]

/-- If the second derivative is given by the coefficients for the exponents that are moved by one,
and the sums of these coefficients are the differences of the row lengths, the operator maps the
vector into the space. -/
theorem rawOperator_mem {X : Submodule ℂ (Role × Fin N → ℂ)} {z : Role × Fin N → ℂ}
    (hMixed : ∀ w : Role × Fin N → ℂ, (∀ z' ∈ X, rowBracket z' w = 0) →
      mixedValue L τ z w = -∑ p, roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) *
        ∑ h ∈ Icc (raisedIndex τ p - L) (raisedIndex τ p), rowDrop z p.1 h * extendRow w p.1 h)
    (hRaised : ∀ (r : Role) (i : ℤ), ∑ p with p.1 = r ∧ raisedIndex τ p = i,
      splitValue (moveExponent τ p 1) =
        if 0 ≤ i then ((S.diagram r).rowLen i.toNat : ℚ) - (S.diagram r).rowLen (i.toNat + 1)
        else 0) :
    rawOperator S L τ z ∈ X := by
  refine mem_of_rowBracket_eq_zero fun w hw ↦ ?_
  rw [rowBracket_rawOperator, hMixed w hw, ← sub_eq_add_neg, sub_eq_zero]
  have h (p : SplitIndex d) : roleSign p.1 * (splitValue (moveExponent τ p 1) : ℂ) *
      ∑ h ∈ Icc (raisedIndex τ p - L) (raisedIndex τ p), rowDrop z p.1 h * extendRow w p.1 h =
      ∑ q : Role × Fin N, if p.1 = q.1 ∧ (q.2 : ℕ) ≤ raisedIndex τ p ∧
        raisedIndex τ p < (q.2 : ℕ) + (L + 1 : ℕ) then roleSign q.1 *
          (splitValue (moveExponent τ p 1) : ℂ) * (rowDrop z q.1 (q.2 : ℕ) * w q) else 0 := by
    rw [sum_Icc_mul_extendRow, Fintype.sum_prod_type,
      sum_eq_single p.1 (fun r _ h ↦ by simp [h.symm]) (by simp), sum_filter, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    simp only [true_and]
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl fun p _ ↦ h p, sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  have hq := congrArg (Rat.cast : ℚ → ℂ) (sum_splitValue_eq_sub hRaised q.1 q.2 (L + 1))
  push_cast at hq
  rw [← sum_filter, ← sum_mul, ← mul_sum]
  push_cast
  rw [hq, ← add_assoc]
  ring

end Raw

section Rank

open Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The polynomial with the roots `i` for `m ≤ i < n`. -/
private def rootProduct (m n : ℕ) : ℂ[X] := ∏ i ∈ Ico m n, (X - C (i : ℂ))

private theorem isCoprime_rootProduct {m n k : ℕ} :
    IsCoprime (rootProduct m n) (rootProduct n k) :=
  IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun h hh ↦
    isCoprime_X_sub_C_of_isUnit_sub <| (sub_ne_zero.mpr <| Nat.cast_injective.ne <| by
      simp only [mem_Ico] at hi hh; omega).isUnit

private theorem aeval_rootProduct_mem {T : E →ₗ[ℂ] E} {Z : ℕ → Submodule ℂ E} {m n : ℕ}
    (hmn : m ≤ n) (h : ∀ i, m ≤ i → i < n → ∀ v ∈ Z i, T v - (i : ℂ) • v ∈ Z (i + 1))
    {v : E} (hv : v ∈ Z m) : aeval T (rootProduct m n) v ∈ Z n := by
  induction n, hmn using Nat.le_induction with
  | base => simpa [rootProduct] using hv
  | succ n hmn ih =>
    rw [rootProduct, prod_Ico_succ_top hmn, mul_comm, aeval_mul, Module.End.mul_apply, map_sub,
      aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact h n hmn n.lt_succ_self _ (ih fun i hi hin ↦ h i hi (hin.trans n.lt_succ_self))

private theorem aeval_mem {T : E →ₗ[ℂ] E} {Z : Submodule ℂ E} (h : ∀ v ∈ Z, T v ∈ Z) (p : ℂ[X])
    {v : E} (hv : v ∈ Z) : aeval T p v ∈ Z := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simpa [Module.algebraMap_end_apply] using Z.smul_mem a hv
  | add p q hp hq => simpa using Z.add_mem (hp hv) (hq hv)
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, aeval_mul, Module.End.mul_apply, aeval_X]
    exact ih (h v hv)

/-- Let `D` and `D'` map the `i`-th terms of two filtrations into the next ones after the
subtraction of `i`, and let `R` exchange the `j`-th terms and be its own inverse on them. If
`R D' R` is adjoint to `D` for the form on `X j × Y` and `D` preserves `Y`, the rank of the form
is at most the dimension of `X j ⊓ Y`. -/
theorem finrank_range_le_of_operators [FiniteDimensional ℂ E] (B : LinearMap.BilinForm ℂ E)
    {X X' : ℕ → Submodule ℂ E} {Y : Submodule ℂ E} {D D' R : E →ₗ[ℂ] E} {d j : ℕ} (hjd : j ≤ d)
    (hX : X 0 = ⊤) (hX' : Antitone X') (hX'd : X' (d + 1) = ⊥)
    (hD : ∀ i ≤ d, ∀ v ∈ X i, D v - (i : ℂ) • v ∈ X (i + 1))
    (hD' : ∀ i ≤ d, ∀ v ∈ X' i, D' v - (i : ℂ) • v ∈ X' (i + 1)) (hY : ∀ w ∈ Y, D w ∈ Y)
    (hR : ∀ v ∈ X j, R v ∈ X' j) (hR' : ∀ v ∈ X' j, R v ∈ X j) (hRR : ∀ v ∈ X j, R (R v) = v)
    (hRR' : ∀ v ∈ X' j, R (R v) = v)
    (hAdjoint : ∀ v ∈ X j, ∀ w ∈ Y, B v (D w) = B (R (D' (R v))) w) :
    finrank ℂ (LinearMap.range (B.domRestrict₁₂ (X j) Y)) ≤
      finrank ℂ (X j ⊓ Y : Submodule ℂ E) := by
  have hj' (v) (hv : v ∈ X' j) : D' v ∈ X' j := by
    simpa using add_mem (hX' j.le_succ (hD' j hjd v hv)) ((X' j).smul_mem (j : ℂ) hv)
  -- The adjunction holds for all polynomials in the operators.
  have hAdjoint' (p : ℂ[X]) : ∀ v ∈ X j, ∀ w ∈ Y,
      B v (aeval D p w) = B (R (aeval D' p (R v))) w := by
    induction p using Polynomial.induction_on with
    | C a =>
      intro v hv w _
      simp [Module.algebraMap_end_apply, hRR v hv]
    | add p q hp hq =>
      intro v hv w hw
      simp [hp v hv w hw, hq v hv w hw]
    | monomial n a ih =>
      intro v hv w hw
      have hu := aeval_mem hj' (C a * Polynomial.X ^ n) (hR v hv)
      rw [pow_succ, ← mul_assoc, aeval_mul, Module.End.mul_apply, aeval_X, ih v hv _ (hY w hw),
        hAdjoint _ (hR' _ hu) w hw, hRR' _ hu, mul_comm _ Polynomial.X,
        map_mul _ Polynomial.X, Module.End.mul_apply, aeval_X]
  -- A polynomial with the values `0` for `i < j` and `1` for `j ≤ i ≤ d`.
  obtain ⟨a, b, hab⟩ := isCoprime_rootProduct (m := 0) (n := j) (k := d + 1)
  let f := rootProduct 0 j * a
  have hfY (w) (hw : w ∈ Y) : aeval D f w ∈ X j ⊓ Y := by
    refine ⟨?_, aeval_mem hY f hw⟩
    rw [aeval_mul, Module.End.mul_apply]
    exact aeval_rootProduct_mem j.zero_le (fun i _ hi ↦ hD i (hi.le.trans hjd))
      (hX ▸ Submodule.mem_top)
  have hf' (v) (hv : v ∈ X' j) : aeval D' f v = v := by
    have h := aeval_rootProduct_mem (hjd.trans d.le_succ)
      (fun i _ hi ↦ hD' i (Nat.lt_succ_iff.mp hi)) hv
    rw [hX'd, Submodule.mem_bot] at h
    have h' := congrArg (aeval D' · v) hab
    simp only [aeval_add, LinearMap.add_apply, map_one, Module.End.one_apply] at h'
    rwa [map_mul _ b, Module.End.mul_apply, h, map_zero, add_zero, mul_comm] at h'
  have hB : B.domRestrict₁₂ (X j) Y = ((aeval D f).restrict hfY).dualMap ∘ₗ
      B.domRestrict₁₂ (X j) (X j ⊓ Y) := by
    ext v w
    have h := hAdjoint' f v v.2 w w.2
    rw [hf' _ (hR v v.2), hRR v v.2] at h
    exact h.symm
  rw [hB]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  exact (LinearMap.finrank_range_le _).trans_eq Subspace.dual_finrank_eq

end Rank

end QtSelection.ContentRule
