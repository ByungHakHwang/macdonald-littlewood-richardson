import QtSelection.LR.Cone.Face
import QtSelection.LR.Hive.Measure

/-!
# Nonnegativity and zero densities in the lattice measure

The actual bounded edges and rays are nonnegative sums of rhombus slacks and
the two final input parts. The slacks and final input parts themselves occur
as densities. This yields the cone criterion for a normalized labelling and
the description of a minimal face by containment of measure supports.
-/

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ}

/-- The bounded edges and exterior rays of the triangular lattice measure. -/
inductive DensityIndex (n : ℕ) where
  | vertical (j i : ℕ) (hji : j ≤ i) (hin : i < n)
  | horizontal (j i : ℕ) (hji : j < i) (hin : i ≤ n)
  | diagonal (j i : ℕ) (hji : j ≤ i) (hin : i < n)
  | rayLeft (i : ℕ) (hin : i ≤ n)
  | rayRight (i : ℕ) (hin : i ≤ n)
  | rayDiagonal (i : ℕ) (hin : i ≤ n)

/-- Evaluate one actual edge or ray density. -/
def density {A : Type*} [AddCommGroup A] (f : Vertex n → A) : DensityIndex n → A
  | .vertical j i _ _ => verticalDensity f j i
  | .horizontal j i _ _ => horizontalDensity f j i
  | .diagonal j i _ _ => diagonalDensity f j i
  | .rayLeft i _ => leftRay f i
  | .rayRight i _ => rightRay f i
  | .rayDiagonal i _ => diagonalRay f i

private inductive Primitive (n : ℕ) where
  | vertical (j i : ℕ) (hj : 0 < j) (hji : j ≤ i) (hin : i < n)
  | horizontal (j i : ℕ) (hji : j < i) (hin : i < n)
  | diagonal (j i : ℕ) (hji : j < i) (hin : i < n)
  | lastLeft (hn : 0 < n)
  | lastRight (hn : 0 < n)

private def generator (r : Primitive n) (f : Vertex n → ℝ) : ℝ :=
  match r with
  | .vertical j i _ _ _ => verticalSlack f j i
  | .horizontal j i _ _ => horizontalSlack f j i
  | .diagonal j i _ _ => diagonalSlack f j i
  | .lastLeft _ => leftPart f n
  | .lastRight _ => rightPart f n

private theorem primitive_is_density (r : Primitive n) :
    ∃ d : DensityIndex n, ∀ f : Vertex n → ℝ, generator r f = density f d := by
  cases r with
  | vertical j i hj hji hin =>
    refine ⟨.vertical j i hji hin, fun f ↦ ?_⟩
    simp [generator, density, verticalDensity, hji, hin, Nat.ne_of_gt hj]
  | horizontal j i hji hin =>
    refine ⟨.horizontal j i hji hin.le, fun f ↦ ?_⟩
    simp [generator, density, horizontalDensity, hji, hin.le, Nat.ne_of_lt hin]
  | diagonal j i hji hin =>
    refine ⟨.diagonal j i hji.le hin, fun f ↦ ?_⟩
    simp [generator, density, diagonalDensity, hji.le, hin, Nat.ne_of_lt hji]
  | lastLeft hn => exact ⟨.rayLeft n le_rfl, fun f ↦ (leftRay_last f hn).symm⟩
  | lastRight hn => exact ⟨.rayRight n le_rfl, fun f ↦ (rightRay_last f hn).symm⟩

private theorem pointwise_sum_mem {ι : Type*} (S : AddSubmonoid ((Vertex n → ℝ) → ℝ))
    (s : Finset ι) (p : ι → (Vertex n → ℝ) → ℝ) (hp : ∀ i ∈ s, p i ∈ S) :
    (fun f ↦ ∑ i ∈ s, p i f) ∈ S := by
  have h := funext fun f ↦ Finset.sum_apply f s p
  exact h ▸ S.sum_mem hp

private theorem generators_to_densities (S : AddSubmonoid ((Vertex n → ℝ) → ℝ))
    (hGen : ∀ r, generator r ∈ S) (d : DensityIndex n) : (fun f ↦ density f d) ∈ S := by
  have hVerticalLeft (i : ℕ) (hin : i < n) : (fun f ↦ verticalDensity f 0 i) ∈ S := by
    simp_rw [verticalDensity_left_eq_sum _ hin]
    refine pointwise_sum_mem S _ (fun k f ↦ horizontalSlack f 0 (k + 1)) ?_
    intro k hk
    have hki : k < i := Finset.mem_range.mp hk
    exact hGen (.horizontal 0 (k + 1) (by omega) (by omega))
  have hHorizontalRight (j : ℕ) (hjn : j < n) : (fun f ↦ horizontalDensity f j n) ∈ S := by
    simp_rw [horizontalDensity_right_eq_sum _ hjn]
    apply S.add_mem (hGen (.lastLeft (by omega)))
    refine pointwise_sum_mem S _ (fun k f ↦ diagonalSlack f k (n - 1)) ?_
    intro k hk
    have hkj : k < j := Finset.mem_range.mp hk
    exact hGen (.diagonal k (n - 1) (by omega) (by omega))
  have hDiagonal (i : ℕ) (hin : i < n) : (fun f ↦ diagonalDensity f i i) ∈ S := by
    simp_rw [diagonalDensity_diagonal_eq_sum _ hin]
    apply S.add_mem (hGen (.lastRight (by omega)))
    refine pointwise_sum_mem S _ (fun k f ↦ verticalSlack f k k) ?_
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
    exact hGen (.vertical k k (by omega) le_rfl hk₂)
  cases d with
  | vertical j i hji hin =>
    by_cases h : j = 0
    · subst j
      exact hVerticalLeft i hin
    · simp_rw [density, verticalDensity, ite_eq_left (And.intro hji hin), ite_eq_right h]
      exact hGen (.vertical j i (by omega) hji hin)
  | horizontal j i hji hin =>
    by_cases h : i = n
    · subst i
      exact hHorizontalRight j hji
    · simp_rw [density, horizontalDensity, ite_eq_left (And.intro hji hin), ite_eq_right h]
      exact hGen (.horizontal j i hji (by omega))
  | diagonal j i hji hin =>
    by_cases h : j = i
    · subst j
      exact hDiagonal i hin
    · simp_rw [density, diagonalDensity, ite_eq_left (And.intro hji hin), ite_eq_right h]
      exact hGen (.diagonal j i (by omega) hin)
  | rayLeft i hin =>
    by_cases hn : n = 0
    · have hi : i = 0 := by omega
      subst n
      subst i
      change (fun f ↦ leftRay f 0) ∈ S
      rw [show (fun f : Vertex 0 → ℝ ↦ leftRay f 0) = 0 from
        funext fun f ↦ by simp [leftRay, outputPart, leftPart]]
      exact S.zero_mem
    rcases eq_or_lt_of_le hin with rfl | hlt
    · simp_rw [density, leftRay_last _ (Nat.pos_of_ne_zero hn)]
      exact hGen (.lastLeft (Nat.pos_of_ne_zero hn))
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
    · simp_rw [density, leftRay_zero_eq_density _ hlt]
      exact hDiagonal 0 hlt
    simp_rw [density, leftRay_eq_slacks _ hi hlt]
    exact S.add_mem (hGen (.horizontal 0 i hi hlt)) (hGen (.diagonal 0 i hi hlt))
  | rayRight i hin =>
    by_cases hn : n = 0
    · have hi : i = 0 := by omega
      subst n
      subst i
      change (fun f ↦ rightRay f 0) ∈ S
      rw [show (fun f : Vertex 0 → ℝ ↦ rightRay f 0) = 0 from
        funext fun f ↦ by simp [rightRay, outputPart, rightPart]]
      exact S.zero_mem
    rcases eq_or_lt_of_le hin with rfl | hlt
    · simp_rw [density, rightRay_last _ (Nat.pos_of_ne_zero hn)]
      exact hGen (.lastRight (Nat.pos_of_ne_zero hn))
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
    · simp_rw [density, rightRay_zero_eq_density _ hlt]
      exact S.add_mem (hGen (.lastLeft hlt)) (hVerticalLeft (n - 1) (by omega))
    simp_rw [density, rightRay_eq_slacks _ hi hlt]
    exact S.add_mem (hGen (.vertical i (n - 1) hi (by omega) (by omega)))
      (hGen (.diagonal (i - 1) (n - 1) (by omega) (by omega)))
  | rayDiagonal i hin =>
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
    · change (fun f ↦ diagonalRay f 0) ∈ S
      exact S.zero_mem
    rcases eq_or_lt_of_le hin with rfl | hlt
    · simp_rw [density, diagonalRay_last_eq_density _ hi]
      exact S.add_mem (hGen (.lastRight hi)) (hHorizontalRight (i - 1) (by omega))
    simp_rw [density, diagonalRay_eq_slacks _ hi hlt]
    exact S.add_mem (hGen (.horizontal (i - 1) i (by omega) hlt))
      (hGen (.vertical i i hi le_rfl hlt))

private theorem leftPart_boundaryMap (f : Vertex n → ℝ) (i : Fin n) :
    leftPart f (i.val + 1) = (Hive.boundaryMap f).1 i := by
  rw [leftPart, ite_eq_left (by omega), Nat.add_sub_cancel,
    valueAt_chart f (j := 0) (i := (i : ℕ) + 1) (by omega) (by omega),
    valueAt_chart f (j := 0) (i := (i : ℕ)) (by omega) (by omega)]
  rfl

private theorem rightPart_boundaryMap (f : Vertex n → ℝ) (i : Fin n) :
    rightPart f (i.val + 1) = (Hive.boundaryMap f).2.1 i := by
  rw [rightPart, ite_eq_left (by omega), Nat.add_sub_cancel,
    valueAt_chart f (j := (i : ℕ) + 1) (i := n) (by omega) le_rfl,
    valueAt_chart f (j := (i : ℕ)) (i := n) (by omega) le_rfl]
  rfl

private def primitiveConstraint (r : Primitive n) : Cone.HiveConstraint n :=
  match r with
  | .vertical j i hj hji hin =>
    .inr (.inr (.inl ⟨(⟨j - 1, by omega⟩, ⟨i, hin⟩), show (j - 1 : ℕ) < i by omega⟩))
  | .horizontal j i hji hin =>
    .inr (.inr (.inr (.inl ⟨Vertex.chart n j (i - 1) (by omega) (by omega),
      show (i - 1) + 2 ≤ n by omega⟩)))
  | .diagonal j i hji hin => .inr (.inl ⟨(⟨j, by omega⟩, ⟨i, hin⟩), hji⟩)
  | .lastLeft hn => .inr (.inr (.inr (.inr (false, ⟨n - 1, by omega⟩))))
  | .lastRight hn => .inr (.inr (.inr (.inr (true, ⟨n - 1, by omega⟩))))

private theorem generator_eq_constraint (r : Primitive n) (f : Vertex n → ℝ) :
    generator r f = Cone.hiveConstraint n (primitiveConstraint r) f := by
  cases r with
  | vertical j i hj hji hin =>
    have h₁ : (j - 1) + 1 = j := by omega
    have h₂ : (j - 1) + 2 = j + 1 := by omega
    simp only [generator, primitiveConstraint, verticalSlack, Cone.hiveConstraint, h₁, h₂]
    simp only [valueAt_chart f hji hin.le, valueAt_chart f (j := j) (i := i + 1) (by omega) (by omega),
      valueAt_chart f (j := j - 1) (i := i) (by omega) hin.le,
      valueAt_chart f (j := j + 1) (i := i + 1) (by omega) (by omega)]
    rfl
  | horizontal j i hji hin =>
    have h₁ : (i - 1) + 1 = i := by omega
    have h₂ : (i - 1) + 2 = i + 1 := by omega
    simp only [generator, horizontalSlack]
    rw [valueAt_chart f hji.le hin.le,
      valueAt_chart f (j := j + 1) (i := i) (by omega) hin.le,
      valueAt_chart f (j := j) (i := i - 1) (by omega) (by omega),
      valueAt_chart f (j := j + 1) (i := i + 1) (by omega) (by omega)]
    change _ = f (Vertex.chart n j (i - 1 + 1) (by omega) (by omega)) +
      f (Vertex.chart n (j + 1) (i - 1 + 1) (by omega) (by omega)) -
       (f (Vertex.chart n j (i - 1) (by omega) (by omega)) +
        f (Vertex.chart n (j + 1) (i - 1 + 2) (by omega) (by omega)))
    simp only [h₁, h₂]
  | diagonal j i hji hin =>
    simp only [generator, primitiveConstraint, diagonalSlack, Cone.hiveConstraint]
    simp only [valueAt_chart f hji.le hin.le,
      valueAt_chart f (j := j + 1) (i := i + 1) (by omega) (by omega),
      valueAt_chart f (j := j + 1) (i := i) (by omega) hin.le,
      valueAt_chart f (j := j) (i := i + 1) (by omega) (by omega)]
    rfl
  | lastLeft hn =>
    have h : n - 1 + 1 = n := by omega
    change leftPart f n = (Hive.boundaryMap f).1 ⟨n - 1, by omega⟩
    rw [← leftPart_boundaryMap, h]
  | lastRight hn =>
    have h : n - 1 + 1 = n := by omega
    change rightPart f n = (Hive.boundaryMap f).2.1 ⟨n - 1, by omega⟩
    rw [← rightPart_boundaryMap, h]

private theorem constraints_from_densities (S : AddSubmonoid ((Vertex n → ℝ) → ℝ))
    (hd : ∀ d, (fun f ↦ density f d) ∈ S)
    (h0 : (fun f ↦ f (Vertex.origin n)) ∈ S)
    (hn0 : (fun f ↦ -f (Vertex.origin n)) ∈ S) (a : Cone.HiveConstraint n) :
    (fun f ↦ Cone.hiveConstraint n a f) ∈ S := by
  have hGen (r : Primitive n) : generator r ∈ S := by
    obtain ⟨d, h⟩ := primitive_is_density r
    simpa only [funext h] using hd d
  rcases a with (b | (a | (a | (a | ⟨b, i⟩))))
  · cases b
    · exact h0
    · exact hn0
  · rcases a with ⟨⟨j, i⟩, hji⟩
    have h := hGen (.diagonal j i hji i.isLt)
    simpa only [show generator (.diagonal j i hji i.isLt) = _ from
      funext (generator_eq_constraint _), primitiveConstraint] using h
  · rcases a with ⟨⟨j, i⟩, hji⟩
    have hji' : (j : ℕ) < (i : ℕ) := hji
    let r : Primitive n := .vertical (j + 1) i (Nat.zero_lt_succ _) (by omega) i.isLt
    simpa only [show generator r = _ from funext (generator_eq_constraint r), r,
      primitiveConstraint, Nat.add_sub_cancel] using hGen r
  · rcases a with ⟨⟨⟨j, i⟩, hji⟩, hin⟩
    have hji' : (j : ℕ) ≤ (i : ℕ) := hji
    have hin' : (i : ℕ) + 2 ≤ n := hin
    have hChart : Vertex.chart n j i hji' (by omega) = (⟨(j, i), hji⟩ : Vertex n) :=
      Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    let r : Primitive n := .horizontal j (i + 1) (by omega) (by omega)
    simpa only [show generator r = _ from funext (generator_eq_constraint r), r,
      primitiveConstraint, Nat.add_sub_cancel, hChart] using hGen r
  · have hi : 0 < i.val + 1 := Nat.succ_pos _
    have hin : i.val + 1 ≤ n := i.isLt
    cases b
    · have h : (fun f : Vertex n → ℝ ↦ leftPart f (i + 1)) ∈ S := by
        simp_rw [leftPart_eq_sum_rays _ hi hin]
        apply S.add_mem (hGen (.lastLeft (by omega)))
        refine pointwise_sum_mem S _ (fun k f ↦ leftRay f k) ?_
        intro k hk
        exact hd (.rayLeft k (Finset.mem_Ico.mp hk).2.le)
      change (fun f ↦ (Hive.boundaryMap f).1 i) ∈ S
      simpa only [leftPart_boundaryMap] using h
    · have h : (fun f : Vertex n → ℝ ↦ rightPart f (i + 1)) ∈ S := by
        simp_rw [rightPart_eq_sum_rays _ hi hin]
        apply S.add_mem (hGen (.lastRight (by omega)))
        refine pointwise_sum_mem S _ (fun k f ↦ rightRay f k) ?_
        intro k hk
        exact hd (.rayRight k (Finset.mem_Ico.mp hk).2.le)
      change (fun f ↦ (Hive.boundaryMap f).2.1 i) ∈ S
      simpa only [rightPart_boundaryMap] using h

/-- Every density on the lattice measure of a point of the positive hive cone is nonnegative. -/
theorem density_nonnegative {f : Vertex n → ℝ} (hf : f ∈ Cone.positiveHiveLabels n)
    (d : DensityIndex n) : 0 ≤ density f d := by
  let S : AddSubmonoid ((Vertex n → ℝ) → ℝ) := {
    carrier := {p | 0 ≤ p f}
    zero_mem' := by change (0 : ℝ) ≤ 0; exact le_rfl
    add_mem' := by
      intro a b ha hb
      change 0 ≤ a f + b f
      exact add_nonneg ha hb }
  have hGen (r : Primitive n) : generator r ∈ S := by
    change 0 ≤ generator r f
    rw [generator_eq_constraint]
    exact hf (primitiveConstraint r)
  exact generators_to_densities S hGen d

/-- A normalized labelling is in the positive-input hive cone exactly when
its lattice measure is nonnegative. -/
theorem mem_positiveHiveLabels_iff_density_nonnegative {f : Vertex n → ℝ}
    (h0 : f (Vertex.origin n) = 0) :
    f ∈ Cone.positiveHiveLabels n ↔ ∀ d, 0 ≤ density f d := by
  refine ⟨fun hf d ↦ density_nonnegative hf d, fun hd ↦ ?_⟩
  let S : AddSubmonoid ((Vertex n → ℝ) → ℝ) := {
    carrier := {p | 0 ≤ p f}
    zero_mem' := by change (0 : ℝ) ≤ 0; exact le_rfl
    add_mem' := by
      intro a b ha hb
      change 0 ≤ a f + b f
      exact add_nonneg ha hb }
  have h0' : (fun g : Vertex n → ℝ ↦ g (Vertex.origin n)) ∈ S := h0.ge
  have hn0 : (fun g : Vertex n → ℝ ↦ -g (Vertex.origin n)) ∈ S := neg_nonneg.mpr h0.le
  intro a
  exact constraints_from_densities S hd h0' hn0 a

/-- The support of the lattice measure is its set of nonzero edges and rays. -/
def support (f : Vertex n → ℝ) : Set (DensityIndex n) := {d | density f d ≠ 0}

private def nonnegativeZeroTransfer (f g : Vertex n → ℝ) : AddSubmonoid ((Vertex n → ℝ) → ℝ) where
  carrier := {p | 0 ≤ p f ∧ (p f = 0 → p g = 0)}
  zero_mem' := ⟨le_rfl, fun _ ↦ rfl⟩
  add_mem' ha hb := by
    refine ⟨add_nonneg ha.1 hb.1, fun hab ↦ ?_⟩
    obtain ⟨ha', hb'⟩ := (add_eq_zero_iff_of_nonneg ha.1 hb.1).mp hab
    exact (add_eq_zero_iff_of_nonneg (ha.2 ha').ge (hb.2 hb').ge).mpr ⟨ha.2 ha', hb.2 hb'⟩

/-- The minimal face at a positive hive consists of the positive hives whose
lattice measure vanishes on each edge and ray where the base hive vanishes. -/
theorem mem_activeFace_iff_support_subset {f g : Vertex n → ℝ}
    (hf : f ∈ Cone.positiveHiveLabels n) (hg : g ∈ Cone.positiveHiveLabels n) :
    g ∈ Cone.activeFace (Cone.hiveConstraint n) f ↔ support g ⊆ support f := by
  constructor
  · intro hFace d
    apply mt
    let S := nonnegativeZeroTransfer f g
    have hGen (r : Primitive n) : generator r ∈ S := by
      change 0 ≤ generator r f ∧ (generator r f = 0 → generator r g = 0)
      simp_rw [generator_eq_constraint]
      exact ⟨hf (primitiveConstraint r), hFace.2 (primitiveConstraint r)⟩
    exact (show 0 ≤ density f d ∧ (density f d = 0 → density g d = 0) from
      generators_to_densities S hGen d).2
  · intro hSupp
    let S := nonnegativeZeroTransfer f g
    have hd (d : DensityIndex n) : (fun z ↦ density z d) ∈ S :=
      ⟨density_nonnegative hf d, not_imp_not.mp (hSupp (a := d))⟩
    have hf0 := (Cone.mem_positiveHiveLabels_iff.mp hf).1
    have hg0 := (Cone.mem_positiveHiveLabels_iff.mp hg).1
    have h0 : (fun z : Vertex n → ℝ ↦ z (Vertex.origin n)) ∈ S := ⟨hf0.ge, fun _ ↦ hg0⟩
    have hn0 : (fun z : Vertex n → ℝ ↦ -z (Vertex.origin n)) ∈ S :=
      ⟨neg_nonneg.mpr hf0.le, fun _ ↦ by change -g (Vertex.origin n) = 0; rw [hg0, neg_zero]⟩
    refine ⟨hg, fun a ↦ ?_⟩
    exact (show 0 ≤ Cone.hiveConstraint n a f ∧
      (Cone.hiveConstraint n a f = 0 → Cone.hiveConstraint n a g = 0) from
      constraints_from_densities S hd h0 hn0 a).2

end QtSelection.LR.Hive.Measure
