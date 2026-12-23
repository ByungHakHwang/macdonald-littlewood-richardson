import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.PowerSum

/-!
# Distinct-label sums from polarized power sums

Multiplying by one more polarized power sum either chooses a new point label
or merges the exponent pair with exactly one old label. Induction gives all
distinct-label sums over an arbitrary coefficient ring.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Function

universe u

private def tailEmbedding {ι : Type*} {r : ℕ} (f : Fin (r + 1) ↪ ι) : Fin r ↪ ι :=
  (Fin.succEmb r).trans f

@[simp] private theorem tailEmbedding_apply {ι : Type*} {r : ℕ}
    (f : Fin (r + 1) ↪ ι) (j : Fin r) : tailEmbedding f j = f j.succ := rfl

private def consEmbedding {ι : Type*} {r : ℕ} (f : Fin r ↪ ι) (i : ι)
    (hi : i ∉ Set.range f) : Fin (r + 1) ↪ ι where
  toFun := Fin.cons i f
  inj' := by
    intro a b
    refine Fin.cases ?_ (fun a ↦ ?_) a
    · refine Fin.cases (fun _ ↦ rfl) (fun b h ↦ ?_) b
      exact (hi ⟨b, (by simpa only [Fin.cons_zero, Fin.cons_succ] using h.symm)⟩).elim
    · refine Fin.cases (fun h ↦ ?_) (fun b h ↦ ?_) b
      · exact (hi ⟨a, (by simpa only [Fin.cons_zero, Fin.cons_succ] using h)⟩).elim
      · exact congrArg Fin.succ (f.injective (by simpa only [Fin.cons_succ] using h))

@[simp] private theorem consEmbedding_zero {ι : Type*} {r : ℕ} (f : Fin r ↪ ι) (i : ι)
    (hi : i ∉ Set.range f) : consEmbedding f i hi 0 = i := by
  change Fin.cons (α := fun _ : Fin (r + 1) ↦ ι) i f 0 = i
  exact Fin.cons_zero _ _

@[simp] private theorem consEmbedding_succ {ι : Type*} {r : ℕ} (f : Fin r ↪ ι) (i : ι)
    (hi : i ∉ Set.range f) (j : Fin r) : consEmbedding f i hi j.succ = f j := by
  change Fin.cons (α := fun _ : Fin (r + 1) ↦ ι) i f j.succ = f j
  exact Fin.cons_succ _ _ _

private theorem tail_consEmbedding {ι : Type*} {r : ℕ} (f : Fin r ↪ ι) (i : ι)
    (hi : i ∉ Set.range f) : tailEmbedding (consEmbedding f i hi) = f := by
  ext j
  simp

private def splitHead {ι : Type*} (r : ℕ) :
    (Fin (r + 1) ↪ ι) ≃ (Σ f : Fin r ↪ ι, {i : ι // i ∉ Set.range f}) where
  toFun f := ⟨tailEmbedding f, f 0, by
    rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero j (f.injective hj)⟩
  invFun x := consEmbedding x.1 x.2.val x.2.property
  left_inv := by
    intro f
    ext j
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
  right_inv := by
    rintro ⟨f, i, hi⟩
    refine Sigma.ext (tail_consEmbedding f i hi) ?_
    have hPred (j : ι) : j ∉ Set.range (tailEmbedding (consEmbedding f i hi)) ↔ j ∉ Set.range f := by
      rw [tail_consEmbedding]
    exact (Subtype.heq_iff_coe_eq hPred).mpr (consEmbedding_zero f i hi)

variable (S : Type u) [CommRing S] {n r : ℕ}

/-- The bidegree monomial at a single point label. -/
def labelMonomial (i : OrderedLabel.{u} n) (a : ℕ × ℕ) : OrderedCoordinateRing S n :=
  MvPolynomial.X (i, false) ^ a.1 * MvPolynomial.X (i, true) ^ a.2

theorem labelMonomial_add (i : OrderedLabel.{u} n) (a b : ℕ × ℕ) :
    labelMonomial S i (a + b) = labelMonomial S i a * labelMonomial S i b := by
  change _ ^ (a.1 + b.1) * _ ^ (a.2 + b.2) = _
  simp only [pow_add, labelMonomial]
  exact mul_mul_mul_comm _ _ _ _

/-- The sum over distinct labels of a product with prescribed exponent pairs. -/
def distinctLabelSum (a : Fin r → ℕ × ℕ) : OrderedCoordinateRing S n :=
  ∑ f : Fin r ↪ OrderedLabel.{u} n, ∏ j, labelMonomial S (f j) (a j)

private theorem distinctLabelSum_zero (a : Fin 0 → ℕ × ℕ) :
    distinctLabelSum S (n := n) a = 1 := by
  let e : Fin 0 ↪ OrderedLabel.{u} n := ⟨Fin.elim0, fun j ↦ j.elim0⟩
  let : Unique (Fin 0 ↪ OrderedLabel.{u} n) :=
    { default := e, uniq := fun _ ↦ Embedding.ext (fun j ↦ j.elim0) }
  simp [distinctLabelSum]

private theorem labelMonomial_mul_prod_update (f : Fin r ↪ OrderedLabel.{u} n)
    (a : Fin r → ℕ × ℕ) (b : ℕ × ℕ) (j : Fin r) :
    labelMonomial S (f j) b * (∏ k, labelMonomial S (f k) (a k)) =
      ∏ k, labelMonomial S (f k) (update a j (a j + b) k) := by
  let t := fun k ↦ labelMonomial S (f k) (a k)
  have hUpdate : (fun k ↦ labelMonomial S (f k) (update a j (a j + b) k)) =
      update t j (labelMonomial S (f j) (a j + b)) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [update_of_ne hk, t]
  rw [hUpdate, Finset.prod_update_of_mem (Finset.mem_univ j)]
  change labelMonomial S (f j) b * (∏ k, t k) = _
  rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ j), labelMonomial_add]
  change _ * (labelMonomial S (f j) (a j) * _) = _
  rw [← mul_assoc, mul_comm (labelMonomial S (f j) b), Finset.sdiff_singleton_eq_erase]

/-- The new label either lies off the old image, or contributes to exactly one old slot. -/
theorem polarizedPowerSum_mul_distinctLabelSum (a : Fin (r + 1) → ℕ × ℕ) :
    polarizedPowerSum S n (a 0).1 (a 0).2 * distinctLabelSum S (n := n) (Fin.tail a) =
      distinctLabelSum S a + ∑ j : Fin r,
        distinctLabelSum S (update (Fin.tail a) j (Fin.tail a j + a 0)) := by
  classical
  let t (f : Fin r ↪ OrderedLabel.{u} n) := ∏ j, labelMonomial S (f j) (Fin.tail a j)
  let weight (f : Fin r ↪ OrderedLabel.{u} n) (i : OrderedLabel.{u} n) :=
    labelMonomial S i (a 0) * t f
  have hSplit (f : Fin r ↪ OrderedLabel.{u} n) :
      (∑ i, weight f i) = (∑ i : {i // i ∉ Set.range f}, weight f i) +
        ∑ j : Fin r, weight f (f j) := by
    let : Fintype (Set.range f) := Subtype.fintype (fun i ↦ i ∈ Set.range f)
    have hrange : (∑ i : Set.range f, weight f i) = ∑ j : Fin r, weight f (f j) :=
      ((Equiv.ofInjective f f.injective).sum_comp (fun i : Set.range f ↦ weight f i)).symm
    rw [← hrange, add_comm]
    exact (Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ Set.range f) (weight f)).symm
  have distinct : (∑ f : Fin r ↪ OrderedLabel.{u} n, ∑ i : {i // i ∉ Set.range f}, weight f i) =
      distinctLabelSum S a := by
    let w (x : Σ f : Fin r ↪ OrderedLabel.{u} n, {i // i ∉ Set.range f}) := weight x.1 x.2
    change (∑ f, ∑ i, w ⟨f, i⟩) = _
    rw [← Fintype.sum_sigma w]
    have hPoint (g : Fin (r + 1) ↪ OrderedLabel.{u} n) :
        w (splitHead r g) = ∏ j, labelMonomial S (g j) (a j) := by
      rw [Fin.prod_univ_succ]
      rfl
    have h := (splitHead (ι := OrderedLabel.{u} n) r).sum_comp w
    simpa only [distinctLabelSum, hPoint] using h.symm
  have collisions : (∑ f : Fin r ↪ OrderedLabel.{u} n, ∑ j : Fin r, weight f (f j)) =
      ∑ j : Fin r, distinctLabelSum S (n := n) (update (Fin.tail a) j (Fin.tail a j + a 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro f _
    exact labelMonomial_mul_prod_update S f (Fin.tail a) (a 0) j
  calc
    _ = ∑ f : Fin r ↪ OrderedLabel.{u} n, ∑ i, weight f i := by
      simp only [polarizedPowerSum, distinctLabelSum, weight, t, labelMonomial,
        Finset.mul_sum, Finset.sum_mul]
    _ = _ := by simp only [hSplit, Finset.sum_add_distrib, distinct, collisions]

/-- Every distinct-label sum belongs to any subalgebra containing the power sums. -/
theorem distinctLabelSum_mem (A : Subalgebra S (OrderedCoordinateRing S n))
    (hA : ∀ a b : ℕ, polarizedPowerSum S n a b ∈ A) (a : Fin r → ℕ × ℕ) :
    distinctLabelSum S a ∈ A := by
  induction r with
  | zero => rw [distinctLabelSum_zero]; exact A.one_mem
  | succ r ih =>
    have hsum := polarizedPowerSum_mul_distinctLabelSum (n := n) S a
    have hRest : (∑ j : Fin r, distinctLabelSum S (n := n)
        (update (Fin.tail a) j (Fin.tail a j + a 0))) ∈ A := by
      exact A.sum_mem (fun j _ ↦ ih _)
    have hProduct := A.mul_mem (hA (a 0).1 (a 0).2) (ih (Fin.tail a))
    have hDiff := A.sub_mem hProduct hRest
    rwa [hsum, add_sub_cancel_right] at hDiff

end QtSelection.Geometry.MonomialChart.Atlas
