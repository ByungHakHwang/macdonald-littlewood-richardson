import QtSelection.Macdonald.Duality.LRConjugation

/-!
# The zero-padded two-block Horn inequalities

The classical inequalities on the two padded spectra imply the two-block
inequalities. Complementing all three index sets reverses the inequality
using the common trace condition. The same argument gives the inequalities
with Ressayre's rectangular index partitions.
-/

namespace QtSelection.LR.Horn

/-- The sum of the two input lists equals the sum of the output list. -/
def TraceCondition {a b c : ℕ} (α : Fin a → ℝ) (β : Fin b → ℝ) (γ : Fin c → ℝ) : Prop :=
  (∑ i, α i) + (∑ j, β j) = ∑ k, γ k

/-- Extend the input list by zeros at indices past its length. -/
def padSpectrum {g n : ℕ} (α : Fin g → ℝ) (i : Fin n) : ℝ :=
  if h : i.val < g then α ⟨i.val, h⟩ else 0

@[simp] theorem padSpectrum_same {g : ℕ} (α : Fin g → ℝ) (i : Fin g) :
    padSpectrum α i = α i := by simp [padSpectrum, i.isLt]

@[simp] theorem padSpectrum_castAdd {g : ℕ} (α : Fin g → ℝ) (n : ℕ) (i : Fin g) :
    padSpectrum α (Fin.castAdd n i) = α i := by simp [padSpectrum, i.isLt]

@[simp] theorem padSpectrum_natAdd {g n : ℕ} (α : Fin g → ℝ) (i : Fin n) :
    padSpectrum α (Fin.natAdd g i) = 0 := by simp [padSpectrum]

theorem padSpectrum_nonneg {g n : ℕ} (α : Fin g → ℝ) (hα : ∀ i, 0 ≤ α i) (i : Fin n) :
    0 ≤ padSpectrum α i := by
  unfold padSpectrum
  split
  · exact hα _
  · exact le_rfl

theorem padSpectrum_mul {g n : ℕ} (c : ℝ) (α : Fin g → ℝ) :
    padSpectrum (n := n) (fun i ↦ c * α i) = fun i ↦ c * padSpectrum α i := by
  funext i
  unfold padSpectrum
  split <;> simp

theorem padSpectrum_antitone {g n : ℕ} (α : Fin g → ℝ) (mono : Antitone α) (hα : ∀ i, 0 ≤ α i) :
    Antitone (padSpectrum (n := n) α) := by
  intro i j hij
  by_cases hj : j.val < g
  · have hi : i.val < g := lt_of_le_of_lt hij hj
    simp only [padSpectrum, dite_eq_left hi, dite_eq_left hj]
    exact mono hij
  · simp only [padSpectrum, dite_eq_right hj]
    split
    · exact hα _
    · exact le_rfl

theorem sum_padSpectrum {g n : ℕ} (h : g ≤ n) (α : Fin g → ℝ) :
    ∑ i : Fin n, padSpectrum α i = ∑ i, α i := by
  let e := Fin.castOrderIso (Nat.add_sub_of_le h)
  rw [← e.toEquiv.sum_comp (padSpectrum α)]
  change ∑ i : Fin (g + (n - g)), padSpectrum α (Fin.cast (Nat.add_sub_of_le h) i) = _
  simp only [padSpectrum, Fin.val_cast]
  change ∑ i : Fin (g + (n - g)), padSpectrum α i = _
  rw [Fin.sum_univ_add]
  simp

/-- The classical Horn inequalities for Hermitian eigenvalue lists of common length. -/
def ClassicalInequalities {n : ℕ} (α β γ : Fin n → ℝ) : Prop :=
  ∀ (U V L : Finset (Fin n)), U.card = L.card → V.card = L.card →
    0 < L.card → L.card < n → 0 < coefficient (pi U) (pi V) (pi L) →
    (∑ k ∈ L, γ k) ≤ (∑ i ∈ U, α i) + (∑ j ∈ V, β j)

/-- The two-block Horn inequalities for lists of lengths `r₁`, `r₂`, and `r₁ + r₂`. -/
def TwoBlockInequalities {r₁ r₂ : ℕ} (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ)
    (γ : Fin (r₁ + r₂) → ℝ) : Prop :=
  ∀ (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂))),
    K.card = I.card + J.card → 0 < coefficient (pi I) (pi J) (pi K) →
    (∑ i ∈ I, α i) + (∑ j ∈ J, β j) ≤ ∑ k ∈ K, γ k

/-- The proper-subset inequalities in Ressayre's criterion. -/
def RessayreInequalities {r₁ r₂ : ℕ} (α : Fin r₁ → ℝ) (β : Fin r₂ → ℝ)
    (γ : Fin (r₁ + r₂) → ℝ) : Prop :=
  ∀ (D : Finset (Fin r₁)) (E : Finset (Fin r₂)) (C : Finset (Fin (r₁ + r₂))),
    0 < D.card → D.card < r₁ → 0 < E.card → E.card < r₂ → C.card = D.card + E.card →
    coefficient (tau D) (tau E) (tau C) = 1 →
    (∑ k ∈ C, γ k) ≤ (∑ i ∈ D, α i) + (∑ j ∈ E, β j)

/-- Subtracting each side from the trace gives the complementary inequality. -/
theorem sum_compl_le_iff {a b c : ℕ} {α : Fin a → ℝ} {β : Fin b → ℝ} {γ : Fin c → ℝ}
    (hTrace : TraceCondition α β γ) (I : Finset (Fin a)) (J : Finset (Fin b))
    (K : Finset (Fin c)) :
    (∑ k ∈ Kᶜ, γ k) ≤ (∑ i ∈ Iᶜ, α i) + (∑ j ∈ Jᶜ, β j) ↔
      (∑ i ∈ I, α i) + (∑ j ∈ J, β j) ≤ ∑ k ∈ K, γ k := by
  have ha := Finset.sum_add_sum_compl I α
  have hb := Finset.sum_add_sum_compl J β
  have hc := Finset.sum_add_sum_compl K γ
  unfold TraceCondition at hTrace
  constructor <;> intro h <;> linarith

private def castIndexSet {g n : ℕ} (h : g = n) (X : Finset (Fin g)) : Finset (Fin n) :=
  X.map (Fin.castOrderIso h).toEmbedding

@[simp] private theorem card_castIndexSet {g n : ℕ} (h : g = n) (X : Finset (Fin g)) :
    (castIndexSet h X).card = X.card := Finset.card_map _

@[simp] private theorem pi_castIndexSet {g n : ℕ} (h : g = n) (X : Finset (Fin g)) :
    pi (castIndexSet h X) = pi X := by
  subst n
  simp [castIndexSet]

@[simp] private theorem sum_padSpectrum_castIndexSet {g n a : ℕ} (h : g = n)
    (α : Fin a → ℝ) (X : Finset (Fin g)) :
    ∑ i ∈ castIndexSet h X, padSpectrum α i = ∑ i ∈ X, padSpectrum α i := by
  subst n
  simp [castIndexSet]

@[simp] private theorem sum_padSpectrum_padRight {g a : ℕ} (α : Fin a → ℝ)
    (X : Finset (Fin g)) (n : ℕ) :
    ∑ i ∈ padRight X n, padSpectrum α i = ∑ i ∈ X, padSpectrum α i := by
  rw [padRight, Finset.sum_map]
  rfl

@[simp] private theorem sum_padSpectrum_appendChosen {g : ℕ} (α : Fin g → ℝ)
    (X : Finset (Fin g)) (n : ℕ) :
    ∑ i ∈ appendChosen X n, padSpectrum α i = ∑ i ∈ X, α i := by
  rw [appendChosen, Finset.sum_union (disjoint_appendChosen_blocks X n),
    Finset.sum_map, Finset.sum_map]
  simp

/-- Classical inequalities on zero-padded lists imply every two-block inequality. -/
theorem twoBlockInequalities_of_classical {r₁ r₂ : ℕ} {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (hTrace : TraceCondition α β γ)
    (hHorn : ClassicalInequalities (padSpectrum α) (padSpectrum β) γ) :
    TwoBlockInequalities α β γ := by
  intro I J K hK hc
  have hI : I.card ≤ r₁ := by simpa using Finset.card_le_univ I
  have hJ : J.card ≤ r₂ := by simpa using Finset.card_le_univ J
  by_cases hEmpty : K.card = 0
  · have hI' : I = ∅ := Finset.card_eq_zero.mp (by omega)
    have hJ' : J = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [Finset.card_eq_zero.mp hEmpty, hI', hJ']
  by_cases hFull : K.card = r₁ + r₂
  · have hI' : I = Finset.univ := I.card_eq_iff_eq_univ.mp
      (by simpa using show I.card = r₁ by omega)
    have hJ' : J = Finset.univ := J.card_eq_iff_eq_univ.mp
      (by simpa using show J.card = r₂ by omega)
    have hK' : K = Finset.univ := K.card_eq_iff_eq_univ.mp (by simpa using hFull)
    unfold TraceCondition at hTrace
    simpa only [hI', hJ', hK'] using hTrace.le
  let U := castIndexSet (show r₁ + (r₂ - J.card) + J.card = r₁ + r₂ by omega)
    (padRight (appendChosen Iᶜ (r₂ - J.card)) J.card)
  let V := castIndexSet (show r₂ + (r₁ - I.card) + I.card = r₁ + r₂ by omega)
    (padRight (appendChosen Jᶜ (r₁ - I.card)) I.card)
  obtain ⟨hU, hV, hL⟩ := card_twoBlockComplements I J K hK
  have hUL : U.card = Kᶜ.card := by simpa [U, hL] using hU
  have hVL : V.card = Kᶜ.card := by simpa [V, hL] using hV
  have hPositive : 0 < Kᶜ.card := by omega
  have hProper : Kᶜ.card < r₁ + r₂ := by omega
  have hCoeff : 0 < coefficient (pi U) (pi V) (pi Kᶜ) := by
    simp only [U, V, pi_castIndexSet, coefficient_twoBlockComplements I J K hK]
    exact hc
  have hComp := hHorn U V Kᶜ hUL hVL hPositive hProper hCoeff
  apply (sum_compl_le_iff hTrace I J K).mp
  simpa only [U, V, sum_padSpectrum_castIndexSet, sum_padSpectrum_padRight,
    sum_padSpectrum_appendChosen] using hComp

/-- Conjugating the rectangular index shapes identifies the Ressayre coefficient
with the Horn coefficient of the complementary sets. -/
theorem coefficient_pi_compl {r₁ r₂ : ℕ}
    (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂))) :
    coefficient (pi Iᶜ) (pi Jᶜ) (pi Kᶜ) = coefficient (tau I) (tau J) (tau K) := by
  rw [pi_compl_eq_transpose_tau, pi_compl_eq_transpose_tau, pi_compl_eq_transpose_tau,
    coefficient_transpose]

/-- The cardinality condition for a two-block test is preserved by complementation. -/
theorem card_complement_add {r₁ r₂ : ℕ}
    {I : Finset (Fin r₁)} {J : Finset (Fin r₂)} {K : Finset (Fin (r₁ + r₂))}
    (h : K.card = I.card + J.card) : Kᶜ.card = Iᶜ.card + Jᶜ.card := by
  have hi : I.card ≤ r₁ := by simpa using Finset.card_le_univ I
  have hj : J.card ≤ r₂ := by simpa using Finset.card_le_univ J
  simp only [Finset.card_compl, Fintype.card_fin]
  omega

/-- The complementary two-block inequalities give Ressayre's proper-subset tests. -/
theorem ressayreInequalities_of_twoBlock {r₁ r₂ : ℕ} {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ}
    {γ : Fin (r₁ + r₂) → ℝ} (hTrace : TraceCondition α β γ)
    (hHorn : TwoBlockInequalities α β γ) : RessayreInequalities α β γ := by
  intro D E C _ _ _ _ hC hc
  have hCards := card_complement_add hC
  have hCoeff : 0 < coefficient (pi Dᶜ) (pi Eᶜ) (pi Cᶜ) := by
    rw [coefficient_pi_compl, hc]
    decide
  have hComp := (sum_compl_le_iff hTrace Dᶜ Eᶜ Cᶜ).mpr (hHorn Dᶜ Eᶜ Cᶜ hCards hCoeff)
  simpa only [compl_compl] using hComp

end QtSelection.LR.Horn
