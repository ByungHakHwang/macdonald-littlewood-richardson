import QtSelection.ContentRule.RowSpaces

/-!
# Projections onto row spaces and spaces of readings

We define the maps `Π`, `ρ` and `ι` between the vectors on the rows, padded to `N` rows
in each diagram, and the vectors on the cells of hook `(a,l)`. They are given by integer
matrices. If `P` is the right projection onto the space of readings, then `Π - ι (1 - P) ρ`
is the right projection onto the row space, and if `R` is the right projection onto the
row space, then `ρ R ι` is the right projection onto the space of readings.
-/

noncomputable section

namespace QtSelection.ContentRule

open Geometry Geometry.MonomialTangent Geometry.Replication Matrix

section Chains

/-- The order of the positions, including equality. -/
private abbrev Weakly (p q : Position) : Prop := p = q ∨ Precedes p q

private def height : Position → ℤ
  | (.output, i) => -i
  | (_, i) => i + 1

private theorem Precedes.height_lt {p q : Position} (h : Precedes p q) : height p < height q := by
  obtain ⟨r, i⟩ := p
  obtain ⟨r', j⟩ := q
  cases r <;> cases r' <;> simp_all [Precedes, height]

private theorem Precedes.trans {p q s : Position} (h : Precedes p q) (h' : Precedes q s) :
    Precedes p s := by
  obtain ⟨r, i⟩ := p
  obtain ⟨r', j⟩ := q
  obtain ⟨r'', k⟩ := s
  cases r <;> cases r' <;> cases r'' <;> simp_all [Precedes] <;> omega

/-- The positions before a given one form a chain. -/
private theorem Precedes.comparable {p q s : Position} (h : Precedes p s) (h' : Precedes q s) :
    Weakly p q ∨ Precedes q p := by
  obtain ⟨r, i⟩ := p
  obtain ⟨r', j⟩ := q
  obtain ⟨r'', k⟩ := s
  cases r <;> cases r' <;> cases r'' <;> simp [Precedes, Weakly] at * <;> omega

private theorem Weakly.trans_precedes {p q s : Position} (h : Precedes p q) (h' : Weakly q s) :
    Precedes p s := by
  rcases h' with rfl | h'
  exacts [h, h.trans h']

private theorem Weakly.comparable {p q s : Position} (h : Weakly p s) (h' : Weakly q s) :
    Weakly p q ∨ Precedes q p := by
  rcases h with rfl | h
  · exact h'.elim (fun h ↦ .inl (.inl h.symm)) .inr
  · rcases h' with rfl | h'
    exacts [.inl (.inr h), h.comparable h']

variable {ι κ : Type*} {pos : ι → Position} {pos' : κ → Position}

/-- Summation over the last index in an initial segment `A` of a chain. -/
private theorem sum_last [Fintype κ] [DecidableEq κ] (hpos : pos'.Injective)
    (A : Position → Prop) [DecidablePred A] (down : ∀ p q, Precedes p q → A q → A p)
    (comp : ∀ p q, A p → A q → Weakly p q ∨ Precedes q p) (m : κ) :
    (∑ k, (if A (pos' k) ∧ ∀ k', A (pos' k') → ¬ Precedes (pos' k) (pos' k') then (1 : ℤ) else 0) *
      if Weakly (pos' m) (pos' k) then 1 else 0) = if A (pos' m) then 1 else 0 := by
  by_cases hA : ∃ k, A (pos' k)
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k ↦ A (pos' k))
      (fun k ↦ height (pos' k)) (hA.imp fun k hk ↦ by simpa using hk)
    replace hk : A (pos' k) := by simpa using hk
    replace hmax (k') (h : A (pos' k')) : Weakly (pos' k') (pos' k) :=
      (comp _ _ h hk).resolve_right fun h' ↦
        absurd (hmax k' (by simpa using h)) (not_le_of_gt h'.height_lt)
    have hlast (k') : (A (pos' k') ∧ ∀ i, A (pos' i) → ¬ Precedes (pos' k') (pos' i)) ↔ k' = k := by
      constructor
      · exact fun h ↦ hpos ((hmax k' h.1).resolve_right (h.2 k hk))
      · rintro rfl
        refine ⟨hk, fun i hi h ↦ ?_⟩
        rcases hmax i hi with he | h'
        · exact lt_irrefl _ (he ▸ h.height_lt)
        · exact lt_asymm h.height_lt h'.height_lt
    have hm : Weakly (pos' m) (pos' k) ↔ A (pos' m) :=
      ⟨fun h ↦ h.elim (fun h ↦ h ▸ hk) fun h ↦ down _ _ h hk, hmax m⟩
    simp only [hlast, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hm]
  · simp only [not_exists] at hA
    simp [hA]

variable (pos pos') in
/-- The matrix that sums over all indices weakly before a given one. -/
private def sums : Matrix ι κ ℤ := .of fun i k ↦ if Weakly (pos' k) (pos i) then 1 else 0

/-- An index has at most one predecessor. -/
theorem IsPredecessor.unique [Fintype ι] (hpos : pos.Injective) {i j k : ι}
    (hj : IsPredecessor pos j i) (hk : IsPredecessor pos k i) : j = k :=
  hpos (((hj.1.comparable hk.1).resolve_right (hk.2 j hj.1)).resolve_right (hj.2 k hk.1))

variable [Fintype ι] [DecidableEq ι]

variable (pos) in
/-- The matrix of the differences `w i - w (pr i)`. -/
private def differences : Matrix ι ι ℤ :=
  .of fun i j ↦ (if i = j then 1 else 0) - if IsPredecessor pos j i then 1 else 0

variable (pos pos') in
/-- The matrix that takes a vector to its values at the last index weakly before a given
one, or to zero if there is no such index. -/
def lastMatrix [Fintype κ] : Matrix ι κ ℤ := .of fun i k ↦
  if (pos' k = pos i ∨ Precedes (pos' k) (pos i)) ∧
    ∀ k', pos' k' = pos i ∨ Precedes (pos' k') (pos i) → ¬ Precedes (pos' k) (pos' k') then 1 else 0

variable (pos pos') in
/-- The matrix that restricts a vector to the indices with given positions. -/
def pickMatrix : Matrix κ ι ℤ := .of fun k i ↦ if pos i = pos' k then 1 else 0

private theorem differences_mul_sums (hpos : pos.Injective) :
    differences pos * sums pos pos = 1 := by
  ext i m
  have h := sum_last hpos (fun p ↦ Precedes p (pos i)) (fun _ _ ↦ Precedes.trans)
    (fun _ _ ↦ Precedes.comparable) m
  simp only [Matrix.mul_apply, differences, sums, of_apply, sub_mul, Finset.sum_sub_distrib,
    IsPredecessor]
  rw [h]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.one_apply]
  by_cases hi : i = m
  · subst hi
    have hn : ¬ Precedes (pos i) (pos i) := fun h ↦ lt_irrefl _ h.height_lt
    simp [Weakly, hn]
  · have hn : pos m ≠ pos i := fun h ↦ hi (hpos h).symm
    simp [hi, Weakly, hn]

private theorem sums_mul_differences (hpos : pos.Injective) :
    sums pos pos * differences pos = 1 :=
  mul_eq_one_comm.mp (differences_mul_sums hpos)

omit [Fintype ι] [DecidableEq ι] in
private theorem lastMatrix_mul_sums [Fintype κ] [DecidableEq κ] (hpos : pos'.Injective) :
    lastMatrix pos pos' * sums pos' pos' = sums pos pos' := by
  ext i m
  exact sum_last hpos (fun p ↦ Weakly p (pos i)) (fun _ _ h h' ↦ .inr (h'.trans_precedes h))
    (fun _ _ ↦ Weakly.comparable) m

omit [Fintype ι] in
private theorem pickMatrix_apply (hpos : pos.Injective) {j : κ → ι}
    (hj : ∀ k, pos (j k) = pos' k) (k : κ) (i : ι) :
    pickMatrix pos pos' k i = if i = j k then 1 else 0 := by
  simp only [pickMatrix, of_apply, ← hj, hpos.eq_iff]

private theorem pickMatrix_mul_sums (hpos : pos.Injective) {j : κ → ι}
    (hj : ∀ k, pos (j k) = pos' k) :
    pickMatrix pos pos' * sums pos pos' = sums pos' pos' := by
  ext k m
  simp only [Matrix.mul_apply, pickMatrix_apply hpos hj, sums, of_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hj]

private theorem sums_mul_pickMatrix (hpos : pos.Injective) {j : κ → ι}
    (hj : ∀ k, pos (j k) = pos' k) :
    sums pos pos * (pickMatrix pos pos')ᵀ = sums pos pos' := by
  ext i k
  simp only [Matrix.mul_apply, transpose_apply, pickMatrix_apply hpos hj, sums, of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hj]

variable [Fintype κ] [DecidableEq κ]

private theorem pickMatrix_mul_lastMatrix (hpos : pos.Injective) (hpos' : pos'.Injective)
    {j : κ → ι} (hj : ∀ k, pos (j k) = pos' k) :
    pickMatrix pos pos' * lastMatrix pos pos' = 1 := by
  rw [← Matrix.mul_one (_ * _), ← sums_mul_differences hpos', ← Matrix.mul_assoc,
    Matrix.mul_assoc (pickMatrix pos pos'), lastMatrix_mul_sums hpos', pickMatrix_mul_sums hpos hj]

/-- The two maps are adjoint for the bilinear forms of the two sets of indices. -/
private theorem differences_mul_lastMatrix (hpos : pos.Injective) (hpos' : pos'.Injective)
    {j : κ → ι} (hj : ∀ k, pos (j k) = pos' k) :
    differences pos * lastMatrix pos pos' = (pickMatrix pos pos')ᵀ * differences pos' := by
  rw [← Matrix.mul_one (_ * lastMatrix _ _), ← sums_mul_differences hpos', ← Matrix.mul_assoc,
    Matrix.mul_assoc (differences pos), lastMatrix_mul_sums hpos', ← sums_mul_pickMatrix hpos hj,
    ← Matrix.mul_assoc, differences_mul_sums hpos, Matrix.one_mul]

/-- The linear map of an integer matrix. -/
def castLin (K : Type*) [CommRing K] (M : Matrix ι κ ℤ) : (κ → K) →ₗ[K] (ι → K) :=
  Matrix.toLin' (M.map Int.cast)

variable (K : Type*) [CommRing K]

omit [Fintype ι] [DecidableEq ι] in
theorem castLin_apply (M : Matrix ι κ ℤ) (w : κ → K) (i : ι) :
    castLin K M w i = ∑ k, (M i k : K) * w k := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem castLin_mul {σ : Type*} [Fintype σ] [DecidableEq σ] (M : Matrix ι κ ℤ)
    (M' : Matrix κ σ ℤ) : castLin K (M * M') = castLin K M ∘ₗ castLin K M' := by
  rw [castLin, castLin, castLin, ← Matrix.toLin'_mul]
  exact congrArg _ (Matrix.map_mul (f := Int.castRingHom K))

omit [Fintype ι] [DecidableEq ι] in
theorem castLin_eq_mulVec (M : Matrix ι κ ℤ) (w : κ → K) :
    castLin K M w = M.map (Int.cast : ℤ → K) *ᵥ w := rfl

theorem castLin_one : castLin K (1 : Matrix ι ι ℤ) = LinearMap.id := by
  rw [castLin, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.toLin'_one]

omit [Fintype ι] [DecidableEq ι] in
theorem castLin_sub (M M' : Matrix ι κ ℤ) :
    castLin K (M - M') = castLin K M - castLin K M' := by
  rw [castLin, Matrix.map_sub _ Int.cast_sub, map_sub]
  rfl

private theorem rowForm_eq (v w : ι → K) :
    rowForm pos K v w = v ⬝ᵥ castLin K (differences pos) w := by
  rw [rowForm, Matrix.toBilin'_apply', castLin, Matrix.toLin'_apply]
  congr 2
  ext i j
  simp only [differences, Matrix.map_apply, of_apply]
  split_ifs <;> simp

private theorem dotProduct_castLin (M : Matrix ι κ ℤ) (v : ι → K) (w : κ → K) :
    v ⬝ᵥ castLin K M w = castLin K Mᵀ v ⬝ᵥ w := by
  rw [castLin, castLin, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.transpose_map, Matrix.transpose_transpose]

end Chains

section Matrices

variable (T : DiagramTriple) (N a l : ℕ)

/-- The ends of the intervals. -/
abbrev EndRow := {e : Role × Fin N // IsEnd T a l e}

variable {N} in
/-- The row `q` is the row of the interval with the end `e` whose value is used by `Π`.
It is the last row of the interval in an input and the first row in the output. -/
def IsValueRow (e q : Role × Fin N) : Prop :=
  IsEndOf T a l e q ∧ (q.1 ≠ .output → q = e) ∧
    (q.1 = .output → ∀ i < q.2, ¬ IsEndOf T a l e (q.1, i))

variable {N} in
/-- The row `q` is the first row of the tail of the output. -/
def IsTailStart (q : Role × Fin N) : Prop :=
  q.1 = .output ∧ InTail T a l q ∧ ∀ i < q.2, ¬ InTail T a l (q.1, i)

instance (e q : Role × Fin N) : Decidable (IsValueRow T a l e q) := by
  unfold IsValueRow; infer_instance

instance (q : Role × Fin N) : Decidable (IsTailStart T a l q) := by
  unfold IsTailStart; infer_instance

/-- The matrix that takes values at the ends to the vector of `X` with these values. -/
def spread : Matrix (Role × Fin N) (EndRow T N a l) ℤ :=
  .of fun p e ↦ if IsEndOf T a l e p then 1 else 0

/-- The matrix that takes a vector to the values of its image under `Π` at the ends. -/
def endValue : Matrix (EndRow T N a l) (Role × Fin N) ℤ :=
  .of fun e q ↦ (if IsValueRow T a l e.1 q then 1 else 0) -
    if IsTailStart T a l q then 1 else 0

/-- The position of an end. -/
def endPosition (e : EndRow T N a l) : Position := rowPosition e.1

/-- The matrix that takes a vector on the ends to its values at the rows of the cells of
hook `(a,l)`. -/
def cellRestriction : Matrix (hookCells T a l) (EndRow T N a l) ℤ :=
  pickMatrix (endPosition T N a l) (cellPosition T)

/-- The matrix that takes a vector on the cells of hook `(a,l)` to the vector on the ends
whose value is the one of the last cell weakly before the end, or zero if there is none. -/
def cellExtension : Matrix (EndRow T N a l) (hookCells T a l) ℤ :=
  lastMatrix (endPosition T N a l) (cellPosition T)

/-- The matrix of the projection `Π` onto `X`. -/
def rowProjection : Matrix (Role × Fin N) (Role × Fin N) ℤ :=
  spread T N a l * endValue T N a l

/-- The matrix of `ρ`, which gives the values of `Π w` at the rows of the cells of hook
`(a,l)`. -/
def rowRestriction : Matrix (hookCells T a l) (Role × Fin N) ℤ :=
  cellRestriction T N a l * endValue T N a l

/-- The matrix of `ι`. On each interval, its value is the one of the last cell of hook
`(a,l)` whose row is weakly before the end of the interval, or zero if there is none. -/
def rowExtension : Matrix (Role × Fin N) (hookCells T a l) ℤ :=
  spread T N a l * cellExtension T N a l

variable {T N a l}

theorem rowPosition_injective : Function.Injective (rowPosition (N := N)) := by
  rintro ⟨r, i⟩ ⟨r', j⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact Prod.ext rfl (Fin.ext h)

private theorem endPosition_injective : Function.Injective (endPosition T N a l) :=
  fun _ _ h ↦ Subtype.ext (rowPosition_injective h)

theorem cellPosition_injective :
    Function.Injective (cellPosition T (a := a) (l := l)) := by
  rintro ⟨⟨r, i, j⟩, hs⟩ ⟨⟨r', i', j'⟩, ht⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hs' := mem_hookCells.mp hs
  have ht' := mem_hookCells.mp ht
  have h₁ : arm (T.diagram r) (i, j) + (j + 1) = _ := arm_add_column hs'.1
  have h₂ : arm (T.diagram r) (i, j') + (j' + 1) = _ := arm_add_column ht'.1
  have h₃ : arm (T.diagram r) (i, j) = a := congrArg Prod.fst hs'.2
  have h₄ : arm (T.diagram r) (i, j') = a := congrArg Prod.fst ht'.2
  obtain rfl : j = j' := by omega
  rfl

private theorem weakly_output {i j : ℕ} : Weakly (.output, i) (.output, j) ↔ j ≤ i := by
  simp only [Weakly, Prod.mk.injEq, true_and, Precedes]
  omega

private theorem weakly_output_input {r : Role} (hr : r ≠ .output) (i j : ℕ) :
    Weakly (.output, i) (r, j) := by
  cases r <;> simp_all [Weakly, Precedes]

private theorem weakly_input {r r' : Role} (hr : r ≠ .output) {i j : ℕ} :
    Weakly (r, i) (r', j) ↔ r = r' ∧ i ≤ j := by
  cases r <;> cases r' <;> simp_all [Weakly, Precedes, le_iff_eq_or_lt]

private theorem exists_valueRow {e : Role × Fin N} (he : IsEnd T a l e) :
    ∃ q, ∀ q', IsValueRow T a l e q' ↔ q' = q := by
  by_cases hr : e.1 = .output
  · obtain ⟨i, hi, hm⟩ := exists_first (Q := fun i ↦ IsEndOf T a l e (e.1, i))
      ⟨e.2, he.isEndOf_self⟩
    refine ⟨(e.1, i), fun q ↦ ⟨fun h ↦ ?_, ?_⟩⟩
    · obtain ⟨r, j⟩ := q
      obtain rfl : e.1 = r := h.1.2.1
      refine Prod.ext rfl (le_antisymm (not_lt.mp fun hj ↦ h.2.2 hr i hj hi) ?_)
      exact not_lt.mp fun hj ↦ hm j hj h.1
    · rintro rfl
      exact ⟨hi, fun h ↦ absurd hr h, fun _ ↦ hm⟩
  · refine ⟨e, fun q ↦ ⟨fun h ↦ h.2.1 (h.1.2.1 ▸ hr), ?_⟩⟩
    rintro rfl
    exact ⟨he.isEndOf_self, fun _ ↦ rfl, fun h ↦ absurd h hr⟩

theorem IsTailStart.unique {q q' : Role × Fin N} (h : IsTailStart T a l q)
    (h' : IsTailStart T a l q') : q = q' := by
  obtain ⟨r, i⟩ := q
  obtain ⟨r', i'⟩ := q'
  obtain ⟨rfl, hi, hm⟩ := h
  obtain ⟨rfl, hi', hm'⟩ := h'
  exact Prod.ext rfl (le_antisymm (not_lt.mp fun h ↦ hm i' h hi') (not_lt.mp fun h ↦ hm' i h hi))

private theorem sum_tailStart (p : Role × Fin N) :
    (∑ q : Role × Fin N, (if IsTailStart T a l q then (1 : ℤ) else 0) *
      if Weakly (rowPosition p) (rowPosition q) then 1 else 0) =
      if p.1 = .output ∧ InTail T a l p then 1 else 0 := by
  by_cases hp : ∃ i, InTail T a l (Role.output, (i : Fin N))
  · obtain ⟨i, hi, hm⟩ := exists_first hp
    have hq (q : Role × Fin N) : IsTailStart T a l q ↔ q = (.output, i) :=
      ⟨fun h ↦ h.unique ⟨rfl, hi, hm⟩, fun h ↦ h ▸ ⟨rfl, hi, hm⟩⟩
    have hw : Weakly (rowPosition p) (rowPosition ((.output, i) : Role × Fin N)) ↔
        p.1 = .output ∧ InTail T a l p := by
      obtain ⟨r, j⟩ := p
      by_cases hr : r = .output
      · subst hr
        refine weakly_output.trans ((and_iff_right rfl).trans ?_).symm
        exact ⟨fun h ↦ Fin.le_def.mp (not_lt.mp fun hj ↦ hm j hj h),
          fun h k hk ↦ hi k ((Fin.le_def.mpr h).trans hk)⟩
      · exact iff_of_false (fun h ↦ hr ((weakly_input hr).mp h).1) fun h ↦ hr h.1
    simp only [hq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw]
  · have hq (q : Role × Fin N) : ¬ IsTailStart T a l q := by
      obtain ⟨r, j⟩ := q
      rintro ⟨rfl, hj, -⟩
      exact hp ⟨j, hj⟩
    have hp' : ¬ (p.1 = .output ∧ InTail T a l p) := by
      obtain ⟨r, j⟩ := p
      rintro ⟨rfl, hj⟩
      exact hp ⟨j, hj⟩
    simp [hq, hp']

private theorem IsEndOf.le {e e' p : Role × Fin N} (h : IsEndOf T a l e p)
    (h' : IsEnd T a l e') (hr : e'.1 = p.1) (hp : p.2 ≤ e'.2) : e.2 ≤ e'.2 :=
  not_lt.mp fun hlt ↦ h.2.2.2 e'.2 hp hlt (by rw [← hr]; exact h')

private theorem InTail.not_le {e q p : Role × Fin N} (hp : InTail T a l p)
    (h : IsEndOf T a l e q) (hr : p.1 = q.1) : ¬ p.2 ≤ q.2 :=
  fun hle ↦ hp e.2 (hle.trans h.2.2.1) (by rw [hr, ← h.2.1]; exact h.1)

private theorem weakly_valueRow_of_tail {e q p : Role × Fin N} (hq : IsValueRow T a l e q)
    (hp : InTail T a l p) : Weakly (rowPosition p) (rowPosition q) ↔ p.1 = .output := by
  have hle := hp.not_le hq.1
  obtain ⟨r, i⟩ := p
  obtain ⟨r', j⟩ := q
  by_cases hr : r = .output
  · subst hr
    refine iff_of_true ?_ rfl
    by_cases hr' : r' = .output
    · subst hr'
      exact weakly_output.mpr (le_of_not_ge fun h ↦ hle rfl (Fin.le_def.mpr h))
    · exact weakly_output_input hr' _ _
  · refine iff_of_false (fun h ↦ ?_) hr
    obtain ⟨h, h'⟩ := (weakly_input hr).mp h
    exact hle h (Fin.le_def.mpr h')

private theorem weakly_valueRow {e e' q p : Role × Fin N} (hq : IsValueRow T a l e q)
    (hp : IsEndOf T a l e' p) :
    Weakly (rowPosition p) (rowPosition q) ↔ Weakly (rowPosition e') (rowPosition e) := by
  obtain ⟨r, i⟩ := p
  obtain ⟨r', i'⟩ := e'
  obtain ⟨s, j⟩ := q
  obtain ⟨s', j'⟩ := e
  obtain ⟨hqe, hin, hout⟩ := hq
  obtain rfl : r' = r := hp.2.1
  obtain rfl : s' = s := hqe.2.1
  by_cases hr : r' = .output
  · subst hr
    by_cases hs : s' = .output
    · subst hs
      refine weakly_output.trans (Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ weakly_output.symm)
      · exact Fin.le_def.mp (hqe.le hp.1 rfl (le_trans (Fin.le_def.mpr h) hp.2.2.1))
      · refine Fin.le_def.mp (not_lt.mp fun hlt ↦
          hout rfl i hlt ⟨hqe.1, rfl, ?_, fun k hk hk' ↦ ?_⟩)
        · exact hlt.le.trans hqe.2.2.1
        · exact hp.2.2.2 k hk (lt_of_lt_of_le hk' (Fin.le_def.mpr h))
    · exact iff_of_true (weakly_output_input hs _ _) (weakly_output_input hs _ _)
  · refine (weakly_input hr).trans (Iff.trans (and_congr_right ?_) (weakly_input hr).symm)
    rintro rfl
    obtain rfl : j = j' := congrArg Prod.snd (hin hr)
    exact ⟨fun h ↦ Fin.le_def.mp (hp.le hqe.1 rfl (Fin.le_def.mpr h)),
      fun h ↦ le_trans (Fin.le_def.mp hp.2.2.1) h⟩

/-- On each interval, the differences telescope. -/
private theorem endValue_mul_sums :
    endValue T N a l * sums rowPosition rowPosition =
      sums (endPosition T N a l) (endPosition T N a l) * (spread T N a l)ᵀ := by
  ext e p
  obtain ⟨q, hq⟩ := exists_valueRow e.2
  have hqe := (hq q).mpr rfl
  have h₁ : ∑ q', (if IsValueRow T a l e.1 q' then (1 : ℤ) else 0) *
      (if Weakly (rowPosition p) (rowPosition q') then 1 else 0) =
      if Weakly (rowPosition p) (rowPosition q) then 1 else 0 := by
    simp only [hq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mul_apply, endValue, sums, of_apply, sub_mul, Finset.sum_sub_distrib,
    transpose_apply, spread]
  rw [sum_tailStart, h₁]
  rcases inTail_or_isEndOf (T := T) (a := a) (l := l) p with ht | ⟨e', he'⟩
  · have hp (k : EndRow T N a l) : ¬ IsEndOf T a l k.1 p := fun h ↦ h.not_inTail ht
    simp [weakly_valueRow_of_tail hqe ht, ht, hp]
  · have hp (k : EndRow T N a l) : IsEndOf T a l k.1 p ↔ k = ⟨e', he'.1⟩ :=
      ⟨fun h ↦ Subtype.ext (h.unique he'), fun h ↦ h ▸ he'⟩
    simp only [hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      he'.not_inTail, and_false, ite_false, sub_zero]
    exact if_congr (weakly_valueRow hqe he') rfl rfl

private theorem endValue_mul_spread : endValue T N a l * spread T N a l = 1 := by
  ext e e'
  obtain ⟨q, hq⟩ := exists_valueRow e.2
  have hqe := (hq q).mpr rfl
  have ht (q : Role × Fin N) : (if IsTailStart T a l q then (1 : ℤ) else 0) *
      (if IsEndOf T a l e' q then 1 else 0) = 0 := by
    by_cases h : IsTailStart T a l q
    · have he : ¬ IsEndOf T a l e'.1 q := fun h' ↦ h'.not_inTail h.2.1
      simp [he]
    · simp [h]
  have he : IsEndOf T a l e' q ↔ e = e' :=
    ⟨fun h ↦ Subtype.ext (hqe.1.unique h), fun h ↦ h ▸ hqe.1⟩
  simp only [Matrix.mul_apply, endValue, of_apply, sub_mul, spread, ht, hq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, he, sub_zero, Matrix.one_apply]

/-- The map `spread` is adjoint to `endValue`. -/
private theorem differences_mul_endValue :
    differences (endPosition T N a l) * endValue T N a l =
      (spread T N a l)ᵀ * differences rowPosition := by
  rw [← Matrix.mul_one (_ * endValue _ _ _ _), ← sums_mul_differences rowPosition_injective,
    ← Matrix.mul_assoc, Matrix.mul_assoc (differences _), endValue_mul_sums, ← Matrix.mul_assoc,
    differences_mul_sums endPosition_injective, Matrix.one_mul]

end Matrices

section Projections

variable {K U M C : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]
  [AddCommGroup C] [Module K C] {B : LinearMap.BilinForm K U} {B₁ : LinearMap.BilinForm K M}
  {B₂ : LinearMap.BilinForm K C} {s : M →ₗ[K] U} {g : U →ₗ[K] M} {p : M →ₗ[K] C} {c : C →ₗ[K] M}
  {L : Submodule K C} {W : Submodule K U}

/-- The projection `Π - ι (1 - P) ρ` for `Π = s g`, `ρ = p g` and `ι = s c`. -/
private theorem IsRightProjection.extend (hgs : ∀ z, g (s z) = z) (hpc : ∀ y, p (c y) = y)
    (hs : ∀ z w, B (s z) w = B₁ z (g w)) (hc : ∀ z y, B₁ z (c y) = B₂ (p z) y)
    (hW : ∀ w, w ∈ W ↔ ∃ z, s z = w ∧ p z ∈ L) {P : C →ₗ[K] C} (hP : IsRightProjection B₂ L P) :
    IsRightProjection B W (s ∘ₗ g - (s ∘ₗ c) ∘ₗ (LinearMap.id - P) ∘ₗ p ∘ₗ g) := by
  have hQ (w : U) : (s ∘ₗ g - (s ∘ₗ c) ∘ₗ (LinearMap.id - P) ∘ₗ p ∘ₗ g) w =
      s (g w - c (p (g w) - P (p (g w)))) := by simp
  refine ⟨fun w ↦ (hW _).mpr ⟨_, (hQ w).symm, ?_⟩, fun v hv ↦ ?_, fun v hv w ↦ ?_⟩
  · rw [map_sub, hpc, sub_sub_cancel]
    exact hP.mem _
  · obtain ⟨z, rfl, hz⟩ := (hW v).mp hv
    rw [hQ, hgs, hP.fixed _ hz, sub_self, map_zero, sub_zero]
  · obtain ⟨z, rfl, hz⟩ := (hW v).mp hv
    rw [hQ, hs, hs, hgs, map_sub, hc, map_sub, hP.adjoint _ hz, sub_self, sub_zero]

/-- The projection `ρ R ι` for `ρ = p g` and `ι = s c`. -/
private theorem IsRightProjection.restrict (hgs : ∀ z, g (s z) = z) (hpc : ∀ y, p (c y) = y)
    (hs : ∀ z w, B (s z) w = B₁ z (g w)) (hc : ∀ z y, B₁ z (c y) = B₂ (p z) y)
    (hker : ∀ z, (∀ z', p z' = 0 → B₁ z' z = 0) → c (p z) = z)
    (hW : ∀ w, w ∈ W ↔ ∃ z, s z = w ∧ p z ∈ L) {R : U →ₗ[K] U} (hR : IsRightProjection B W R) :
    IsRightProjection B₂ L ((p ∘ₗ g) ∘ₗ R ∘ₗ s ∘ₗ c) := by
  refine ⟨fun y ↦ ?_, fun y hy ↦ ?_, fun v hv y ↦ ?_⟩
  · obtain ⟨z, hz, hL⟩ := (hW _).mp (hR.mem (s (c y)))
    simpa [← hz, hgs] using hL
  · have : s (c y) ∈ W := (hW _).mpr ⟨c y, rfl, by rwa [hpc]⟩
    simp [hR.fixed _ this, hgs, hpc]
  · obtain ⟨z, hz, -⟩ := (hW _).mp (hR.mem (s (c y)))
    have h (z') (hz' : p z' ∈ L) : B₁ z' (c y - z) = 0 := by
      have := hR.adjoint (s z') ((hW _).mpr ⟨z', rfl, hz'⟩) (s (c y))
      rw [← hz, hs, hs, hgs, hgs] at this
      rw [map_sub, this, sub_self]
    have hz' := hker (c y - z) fun z' h₀ ↦ h z' (h₀ ▸ zero_mem L)
    have := h (c v) (by rwa [hpc])
    rw [← hz', hc, hpc, map_sub, hpc, map_sub, sub_eq_zero] at this
    simpa [← hz, hgs] using this.symm

end Projections

section RowProjections

variable (K : Type*) [Field K] {T : DiagramTriple} {N a l : ℕ}

private theorem spread_apply (z : EndRow T N a l → K) {e p : Role × Fin N}
    (h : IsEndOf T a l e p) : castLin K (spread T N a l) z p = z ⟨e, h.1⟩ := by
  have hp (k : EndRow T N a l) : IsEndOf T a l k.1 p ↔ k = ⟨e, h.1⟩ :=
    ⟨fun h' ↦ Subtype.ext (h'.unique h), fun h' ↦ h' ▸ h⟩
  simp [castLin_apply, spread, hp]

private theorem spread_apply_tail (z : EndRow T N a l → K) {p : Role × Fin N}
    (h : InTail T a l p) : castLin K (spread T N a l) z p = 0 := by
  have hp (k : EndRow T N a l) : ¬ IsEndOf T a l k.1 p := fun h' ↦ h'.not_inTail h
  simp [castLin_apply, spread, hp]

/-- The end in the row of a cell of hook `(a,l)`. -/
private def cellEnd (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (s : hookCells T a l) :
    EndRow T N a l :=
  ⟨cellRow hN s, ((exists_cellRow_iff hN _).mp ⟨s, rfl⟩).1⟩

private theorem cellRestriction_eq (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (s : hookCells T a l)
    (e : EndRow T N a l) : cellRestriction T N a l s e =
      if e = cellEnd hN s then 1 else 0 :=
  pickMatrix_apply endPosition_injective (j := cellEnd hN) (fun _ ↦ rfl) s e

private theorem cellRestriction_mul_cellExtension (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) :
    cellRestriction T N a l * cellExtension T N a l = 1 :=
  pickMatrix_mul_lastMatrix endPosition_injective cellPosition_injective (j := cellEnd hN)
    fun _ ↦ rfl

private theorem differences_mul_cellExtension (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) :
    differences (endPosition T N a l) * cellExtension T N a l =
      (cellRestriction T N a l)ᵀ * differences (cellPosition T) :=
  differences_mul_lastMatrix endPosition_injective cellPosition_injective (j := cellEnd hN)
    fun _ ↦ rfl

private theorem sums_mul_cellRestriction (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) :
    sums (endPosition T N a l) (endPosition T N a l) * (cellRestriction T N a l)ᵀ =
      cellExtension T N a l * sums (cellPosition T) (cellPosition T) :=
  (sums_mul_pickMatrix endPosition_injective (j := cellEnd hN) fun _ ↦ rfl).trans
    (lastMatrix_mul_sums cellPosition_injective).symm

private theorem cellRestriction_apply (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    (z : EndRow T N a l → K) (s : hookCells T a l) :
    castLin K (cellRestriction T N a l) z s = z (cellEnd hN s) := by
  simp [castLin_apply, cellRestriction_eq hN]

variable (V : Submodule K (DiagramTangentFamily K T.diagram))

private theorem spread_mem (z : EndRow T N a l → K) :
    castLin K (spread T N a l) z ∈ intervalSpace T N a l K :=
  ⟨fun e p he ↦ by rw [spread_apply K _ he, spread_apply K _ he.1.isEndOf_self],
    fun _ hp ↦ spread_apply_tail K z hp⟩

private theorem spread_ends {w : Role × Fin N → K} (hw : w ∈ intervalSpace T N a l K) :
    castLin K (spread T N a l) (fun e ↦ w e.1) = w := by
  funext p
  rcases inTail_or_isEndOf (T := T) (a := a) (l := l) p with ht | ⟨e, he⟩
  · rw [spread_apply_tail K _ ht, hw.2 p ht]
  · rw [spread_apply K _ he, hw.1 e p he]

private theorem mem_rowSpace_iff_spread (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    (w : Role × Fin N → K) :
    w ∈ rowSpace K T V N l (a + 1) ↔ ∃ z, castLin K (spread T N a l) z = w ∧
      castLin K (cellRestriction T N a l) z ∈ readingSpace K T V a l := by
  rw [mem_rowSpace_iff K V hN]
  constructor
  · rintro ⟨hw, hL⟩
    exact ⟨fun e ↦ w e.1, spread_ends K hw, by rwa [funext (cellRestriction_apply K hN _)]⟩
  · rintro ⟨z, rfl, hL⟩
    refine ⟨spread_mem K z, ?_⟩
    rw [funext (cellRestriction_apply K hN _)] at hL
    convert hL using 1
    exact funext fun s ↦ spread_apply K _ (cellEnd hN s).2.isEndOf_self

/-- An identity of integer matrices that expresses adjointness for the two forms. -/
private theorem adjoint_of_mul_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {pos : ι → Position} {pos' : κ → Position} {M : Matrix ι κ ℤ}
    {M' : Matrix κ ι ℤ} (h : differences pos' * M' = Mᵀ * differences pos) (z : κ → K)
    (w : ι → K) : rowForm pos K (castLin K M z) w = rowForm pos' K z (castLin K M' w) := by
  rw [rowForm_eq, rowForm_eq, ← LinearMap.comp_apply, ← castLin_mul, h, castLin_mul,
    LinearMap.comp_apply, dotProduct_castLin K Mᵀ, Matrix.transpose_transpose]

private theorem endValue_spread (z : EndRow T N a l → K) :
    castLin K (endValue T N a l) (castLin K (spread T N a l) z) = z := by
  rw [← LinearMap.comp_apply, ← castLin_mul, endValue_mul_spread, castLin_one, LinearMap.id_apply]

private theorem cellRestriction_cellExtension (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    (y : hookCells T a l → K) :
    castLin K (cellRestriction T N a l)
      (castLin K (cellExtension T N a l) y) = y := by
  rw [← LinearMap.comp_apply, ← castLin_mul, cellRestriction_mul_cellExtension hN, castLin_one,
    LinearMap.id_apply]

private theorem adjoint_cellExtension (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    (z : EndRow T N a l → K) (y : hookCells T a l → K) :
    rowForm (endPosition T N a l) K z
        (castLin K (cellExtension T N a l) y) =
      rowForm (cellPosition T) K
        (castLin K (cellRestriction T N a l) z) y := by
  rw [rowForm_eq, rowForm_eq, ← LinearMap.comp_apply, ← castLin_mul,
    differences_mul_cellExtension hN, castLin_mul, LinearMap.comp_apply, dotProduct_castLin,
    Matrix.transpose_transpose]

/-- A vector on the ends that is orthogonal to all vectors vanishing at the rows of the
cells is determined by its values at these rows. -/
private theorem cellExtension_cellRestriction (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    (z : EndRow T N a l → K)
    (hz : ∀ z', castLin K (cellRestriction T N a l) z' = 0 →
      rowForm (endPosition T N a l) K z' z = 0) :
    castLin K (cellExtension T N a l)
      (castLin K (cellRestriction T N a l) z) = z := by
  have h : castLin K (cellRestriction T N a l)ᵀ (castLin K (cellRestriction T N a l)
      (castLin K (differences (endPosition T N a l)) z)) =
      castLin K (differences (endPosition T N a l)) z := by
    funext e
    by_cases he : ∃ s, cellEnd hN s = e
    · obtain ⟨s, rfl⟩ := he
      have hs (k : hookCells T a l) : cellEnd hN s = cellEnd hN k ↔ k = s :=
        ⟨fun h ↦ cellPosition_injective (congrArg (endPosition T N a l) h.symm), fun h ↦ h ▸ rfl⟩
      rw [castLin_apply]
      simp [cellRestriction_eq hN, hs, cellRestriction_apply K hN]
    · have h := hz (Pi.single e 1) (funext fun s ↦ by
        rw [cellRestriction_apply K hN]
        exact Pi.single_eq_of_ne (fun h ↦ he ⟨s, h⟩) _)
      rw [rowForm_eq, single_one_dotProduct] at h
      rw [h, castLin_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hs : e ≠ cellEnd hN s := fun h ↦ he ⟨s, h.symm⟩
      simp [cellRestriction_eq hN, hs]
  have h' : castLin K (sums (endPosition T N a l) (endPosition T N a l))
      (castLin K (differences (endPosition T N a l)) z) = z := by
    rw [← LinearMap.comp_apply, ← castLin_mul, sums_mul_differences endPosition_injective,
      castLin_one, LinearMap.id_apply]
  rw [← h, ← LinearMap.comp_apply, ← castLin_mul, sums_mul_cellRestriction hN, castLin_mul,
    LinearMap.comp_apply] at h'
  rw [← h']
  exact congrArg _ (cellRestriction_cellExtension K hN _)

/-! ### The maps `Π`, `ρ` and `ι` -/

variable (T a l) in
/-- The value at the first row of the tail of the output, or zero if this tail is empty. -/
def tailValue (w : Role × Fin N → K) : K := ∑ q, if IsTailStart T a l q then w q else 0

theorem tailValue_eq {q : Role × Fin N} (hq : IsTailStart T a l q) (w : Role × Fin N → K) :
    tailValue K T a l w = w q := by
  have h (q') : IsTailStart T a l q' ↔ q' = q := ⟨fun h ↦ h.unique hq, fun h ↦ h ▸ hq⟩
  simp [tailValue, h]

theorem tailValue_eq_zero (h : ∀ i : Fin N, ¬ InTail T a l (Role.output, i))
    (w : Role × Fin N → K) : tailValue K T a l w = 0 := by
  refine Finset.sum_eq_zero fun q _ ↦ ite_eq_right ?_
  obtain ⟨r, i⟩ := q
  rintro ⟨rfl, hi, -⟩
  exact h i hi

private theorem endValue_apply {e : EndRow T N a l} {q : Role × Fin N}
    (hq : IsValueRow T a l e.1 q) (w : Role × Fin N → K) :
    castLin K (endValue T N a l) w e = w q - tailValue K T a l w := by
  obtain ⟨q', h⟩ := exists_valueRow e.2
  obtain rfl : q = q' := (h q).mp hq
  simp [castLin_apply, endValue, h, sub_mul, Finset.sum_sub_distrib, tailValue]

/-- On an interval, the value of `Π w` is that of `w` at the last row of the interval in an
input and at the first row in the output, minus the value at the start of the output tail. -/
theorem rowProjection_apply {e p q : Role × Fin N} (hp : IsEndOf T a l e p)
    (hq : IsValueRow T a l e q) (w : Role × Fin N → K) :
    castLin K (rowProjection T N a l) w p = w q - tailValue K T a l w := by
  rw [rowProjection, castLin_mul, LinearMap.comp_apply, spread_apply K _ hp,
    endValue_apply K (e := ⟨e, hp.1⟩) hq]

/-- The vector `Π w` lies in `X`. -/
theorem rowProjection_mem (w : Role × Fin N → K) :
    castLin K (rowProjection T N a l) w ∈ intervalSpace T N a l K := by
  rw [rowProjection, castLin_mul, LinearMap.comp_apply]
  exact spread_mem K _

/-- The map `Π` fixes the vectors of `X`. -/
theorem rowProjection_eq_self {w : Role × Fin N → K} (hw : w ∈ intervalSpace T N a l K) :
    castLin K (rowProjection T N a l) w = w := by
  obtain ⟨z, rfl⟩ : ∃ z, castLin K (spread T N a l) z = w := ⟨_, spread_ends K hw⟩
  rw [rowProjection, castLin_mul, LinearMap.comp_apply, endValue_spread]

/-- The values of `ρ w` are those of `Π w` at the rows of the cells of hook `(a,l)`. -/
theorem rowRestriction_apply (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (w : Role × Fin N → K)
    (s : hookCells T a l) : castLin K (rowRestriction T N a l) w s =
      castLin K (rowProjection T N a l) w (cellRow hN s) := by
  rw [rowRestriction, rowProjection, castLin_mul, castLin_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, cellRestriction_apply K hN]
  exact (spread_apply K _ (cellEnd hN s).2.isEndOf_self).symm

/-- The vector `ι y` lies in `X`. -/
theorem rowExtension_mem (y : hookCells T a l → K) :
    castLin K (rowExtension T N a l) y ∈ intervalSpace T N a l K := by
  rw [rowExtension, castLin_mul, LinearMap.comp_apply]
  exact spread_mem K _

/-- The composition `ρ ι` is the identity. -/
theorem rowRestriction_mul_rowExtension (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) :
    rowRestriction T N a l * rowExtension T N a l = 1 := by
  rw [rowRestriction, rowExtension, Matrix.mul_assoc, ← Matrix.mul_assoc (endValue T N a l),
    endValue_mul_spread, Matrix.one_mul, cellRestriction_mul_cellExtension hN]

private theorem rowExtension_apply {e p : Role × Fin N} (h : IsEndOf T a l e p)
    (y : hookCells T a l → K) : castLin K (rowExtension T N a l) y p =
      castLin K (cellExtension T N a l) y ⟨e, h.1⟩ := by
  rw [rowExtension, castLin_mul, LinearMap.comp_apply, spread_apply K _ h]

/-- On the interval that ends in the row of a cell, the value of `ι y` is that of `y`. -/
theorem rowExtension_apply_cell (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {s : hookCells T a l}
    {p : Role × Fin N} (h : IsEndOf T a l (cellRow hN s) p) (y : hookCells T a l → K) :
    castLin K (rowExtension T N a l) y p = y s := by
  rw [rowExtension_apply K h]
  exact (cellRestriction_apply K hN _ s).symm.trans
    (congrFun (cellRestriction_cellExtension K hN y) s)

private theorem cellExtension_eq_sum (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {e : EndRow T N a l} (he : ∀ s : hookCells T a l, cellRow hN s ≠ e) (y : hookCells T a l → K) :
    castLin K (cellExtension T N a l) y e =
      ∑ k, if IsPredecessor (endPosition T N a l) k e then
        castLin K (cellExtension T N a l) y k else 0 := by
  have h₀ : castLin K (differences (endPosition T N a l))
      (castLin K (cellExtension T N a l) y) e = 0 := by
    rw [← LinearMap.comp_apply, ← castLin_mul, differences_mul_cellExtension hN, castLin_mul,
      LinearMap.comp_apply, castLin_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs : e ≠ cellEnd hN s := fun h ↦ he s (congrArg Subtype.val h).symm
    simp [cellRestriction_eq hN, hs]
  rw [castLin_apply] at h₀
  simpa [differences, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using h₀

/-- On any other interval, the value of `ι y` is that on the predecessor of the interval. -/
theorem rowExtension_apply_predecessor (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {e e' p p' : Role × Fin N} (h : IsEndOf T a l e p) (h' : IsEndOf T a l e' p')
    (he : ∀ s : hookCells T a l, cellRow hN s ≠ e)
    (hpr : IsPredecessor (endPosition T N a l) ⟨e', h'.1⟩ ⟨e, h.1⟩) (y : hookCells T a l → K) :
    castLin K (rowExtension T N a l) y p = castLin K (rowExtension T N a l) y p' := by
  have hk (k : EndRow T N a l) :
      IsPredecessor (endPosition T N a l) k ⟨e, h.1⟩ ↔ k = ⟨e', h'.1⟩ :=
    ⟨fun hk ↦ hk.unique endPosition_injective hpr, fun hk ↦ hk ▸ hpr⟩
  rw [rowExtension_apply K h, rowExtension_apply K h',
    cellExtension_eq_sum K hN (e := ⟨e, h.1⟩) he]
  simp [hk]

/-- On an interval without a predecessor that does not end in the row of a cell, the value
of `ι y` is zero. -/
theorem rowExtension_apply_eq_zero (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {e p : Role × Fin N} (h : IsEndOf T a l e p)
    (he : ∀ s : hookCells T a l, cellRow hN s ≠ e)
    (hpr : ∀ k, ¬ IsPredecessor (endPosition T N a l) k ⟨e, h.1⟩) (y : hookCells T a l → K) :
    castLin K (rowExtension T N a l) y p = 0 := by
  rw [rowExtension_apply K h,
    cellExtension_eq_sum K hN (e := ⟨e, h.1⟩) he]
  simp [hpr]

/-! ### The projections -/

/-- For `v` in `X`, the differences telescope on each interval, so `E(v, Π w) = E(v, w)`. -/
theorem rowForm_rowProjection {v : Role × Fin N → K} (hv : v ∈ intervalSpace T N a l K)
    (w : Role × Fin N → K) :
    rowForm rowPosition K v (castLin K (rowProjection T N a l) w) = rowForm rowPosition K v w := by
  have h := adjoint_of_mul_eq K (differences_mul_endValue (T := T) (N := N) (a := a) (l := l))
  obtain ⟨z, rfl⟩ : ∃ z, castLin K (spread T N a l) z = v := ⟨_, spread_ends K hv⟩
  rw [h, h, rowProjection, castLin_mul, LinearMap.comp_apply, endValue_spread]

/-- For `v` in `X`, we have `E(v, ι y) = E(ρ v, y)`. -/
theorem rowForm_rowExtension (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {v : Role × Fin N → K}
    (hv : v ∈ intervalSpace T N a l K) (y : hookCells T a l → K) :
    rowForm rowPosition K v (castLin K (rowExtension T N a l) y) =
      rowForm (cellPosition T) K (castLin K (rowRestriction T N a l) v) y := by
  obtain ⟨z, rfl⟩ : ∃ z, castLin K (spread T N a l) z = v := ⟨_, spread_ends K hv⟩
  rw [adjoint_of_mul_eq K differences_mul_endValue, rowExtension, rowRestriction, castLin_mul,
    castLin_mul, LinearMap.comp_apply, LinearMap.comp_apply, endValue_spread, endValue_spread,
    adjoint_cellExtension K hN]

/-- If `P` is the right projection onto the space of readings, then `Π - ι (1 - P) ρ` is
the right projection onto the row space. -/
theorem isRightProjection_rowSpace (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {P : (hookCells T a l → K) →ₗ[K] (hookCells T a l → K)}
    (hP : IsRightProjection (rowForm (cellPosition T) K) (readingSpace K T V a l) P) :
    IsRightProjection (rowForm rowPosition K) (rowSpace K T V N l (a + 1))
      (castLin K (rowProjection T N a l) - castLin K (rowExtension T N a l) ∘ₗ
        (LinearMap.id - P) ∘ₗ castLin K (rowRestriction T N a l)) := by
  rw [rowProjection, rowExtension, rowRestriction, castLin_mul, castLin_mul, castLin_mul]
  exact hP.extend (endValue_spread K) (cellRestriction_cellExtension K hN)
    (adjoint_of_mul_eq K differences_mul_endValue) (adjoint_cellExtension K hN)
    (mem_rowSpace_iff_spread K V hN)

/-- The previous statement for an integer matrix `P`. -/
theorem isRightProjection_rowSpace_matrix (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {P : Matrix (hookCells T a l) (hookCells T a l) ℤ}
    (hP : IsRightProjection (rowForm (cellPosition T) K) (readingSpace K T V a l)
      (castLin K P)) :
    IsRightProjection (rowForm rowPosition K) (rowSpace K T V N l (a + 1))
      (castLin K (rowProjection T N a l -
        rowExtension T N a l * (1 - P) * rowRestriction T N a l)) := by
  rw [castLin_sub, castLin_mul, castLin_mul, castLin_sub, castLin_one]
  exact isRightProjection_rowSpace K V hN hP

/-- If `R` is the right projection onto the row space, then `ρ R ι` is the right projection
onto the space of readings. -/
theorem isRightProjection_readingSpace (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {R : (Role × Fin N → K) →ₗ[K] (Role × Fin N → K)}
    (hR : IsRightProjection (rowForm rowPosition K) (rowSpace K T V N l (a + 1)) R) :
    IsRightProjection (rowForm (cellPosition T) K) (readingSpace K T V a l)
      (castLin K (rowRestriction T N a l) ∘ₗ R ∘ₗ castLin K (rowExtension T N a l)) := by
  rw [rowExtension, rowRestriction, castLin_mul, castLin_mul]
  exact hR.restrict (endValue_spread K) (cellRestriction_cellExtension K hN)
    (adjoint_of_mul_eq K differences_mul_endValue) (adjoint_cellExtension K hN)
    (cellExtension_cellRestriction K hN) (mem_rowSpace_iff_spread K V hN)

/-- The previous statement for an integer matrix `R`. -/
theorem isRightProjection_readingSpace_matrix (hN : ∀ r, (T.diagram r).colLen 0 ≤ N)
    {R : Matrix (Role × Fin N) (Role × Fin N) ℤ}
    (hR : IsRightProjection (rowForm rowPosition K) (rowSpace K T V N l (a + 1))
      (castLin K R)) :
    IsRightProjection (rowForm (cellPosition T) K) (readingSpace K T V a l)
      (castLin K (rowRestriction T N a l * R * rowExtension T N a l)) := by
  rw [castLin_mul, castLin_mul]
  exact isRightProjection_readingSpace K V hN hR

end RowProjections

end QtSelection.ContentRule
