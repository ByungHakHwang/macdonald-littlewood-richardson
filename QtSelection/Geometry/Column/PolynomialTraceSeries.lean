module

public import QtSelection.Geometry.Column.PolynomialTrace
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The cycle factors of the polynomial permutation trace

A fixed monomial has one exponent on each permutation cycle. Its total
degree is the sum of those exponents weighted by the cycle lengths.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Geometry.Column

variable {α : Type*}

/-- The orbit classes of the action of a permutation, including singleton cycles. -/
def PermutationCycle (σ : Equiv.Perm α) := Quotient (Equiv.Perm.SameCycle.setoid σ)

instance permutationCycleFinite [Finite α] (σ : Equiv.Perm α) : Finite (PermutationCycle σ) :=
  inferInstanceAs (Finite (Quotient (Equiv.Perm.SameCycle.setoid σ)))

instance permutationCycleFintype [Finite α] (σ : Equiv.Perm α) : Fintype (PermutationCycle σ) :=
  Fintype.ofFinite _

/-- The cycle containing a label. -/
def permutationCycleOf (σ : Equiv.Perm α) (i : α) : PermutationCycle σ :=
  Quotient.mk _ i

theorem permutationCycleOf_surjective (σ : Equiv.Perm α) : Function.Surjective (permutationCycleOf σ) :=
  Quotient.mk_surjective

@[simp]
theorem permutationCycleOf_eq_iff (σ : Equiv.Perm α) {i j : α} :
    permutationCycleOf σ i = permutationCycleOf σ j ↔ σ.SameCycle i j :=
  Quotient.eq

/-- The number of labels belonging to a cycle. -/
def permutationCycleLength (σ : Equiv.Perm α) (c : PermutationCycle σ) : ℕ :=
  Nat.card {i : α // permutationCycleOf σ i = c}

theorem permutationCycleLength_pos [Finite α] (σ : Equiv.Perm α) (c : PermutationCycle σ) :
    0 < permutationCycleLength σ c := by
  obtain ⟨i, hi⟩ := permutationCycleOf_surjective σ c
  let : Nonempty {i : α // permutationCycleOf σ i = c} := ⟨⟨i, hi⟩⟩
  exact Nat.card_pos

variable [Finite α] (σ : Equiv.Perm α)

/-- Summing a function of the cycles over all labels weights it by their lengths. -/
theorem sum_cycleLength_mul [Fintype α] (f : PermutationCycle σ → ℕ) :
    ∑ c, permutationCycleLength σ c * f c = ∑ i, f (permutationCycleOf σ i) := by
  classical
  rw [← Fintype.sum_fiberwise' (permutationCycleOf σ) f]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, permutationCycleLength,
    Nat.card_eq_fintype_card, Nat.cast_id]

/-- The common exponent assigned to each cycle by an invariant exponent vector. -/
def exponentOnCycles (a : α →₀ ℕ) (ha : a.mapDomain σ = a) : PermutationCycle σ → ℕ :=
  Quotient.lift (s := Equiv.Perm.SameCycle.setoid σ) a (fun _ _ h ↦ (exponent_mapDomain_eq_iff_constant_on_cycles σ a).mp ha _ _ h)

/-- A fixed degree-`d` monomial amounts to one exponent per cycle, weighted by the cycle length. -/
def fixedDegreeExponentCycleEquiv (d : ℕ) :
    {a : DegreeExponent α d // a.val.mapDomain σ = a.val} ≃
      {v : PermutationCycle σ → ℕ // ∑ c, permutationCycleLength σ c * v c = d} where
  toFun a := by
    let : Fintype α := Fintype.ofFinite α
    refine ⟨exponentOnCycles σ a.val.val a.property, ?_⟩
    rw [sum_cycleLength_mul]
    exact (Finsupp.degree_eq_sum a.val.val).symm.trans a.val.property
  invFun v := by
    let : Fintype α := Fintype.ofFinite α
    let a : α →₀ ℕ := Finsupp.equivFunOnFinite.symm (v.val ∘ permutationCycleOf σ)
    refine ⟨⟨a, ?_⟩, (exponent_mapDomain_eq_iff_constant_on_cycles σ a).mpr ?_⟩
    · rw [Finsupp.degree_eq_sum]
      change ∑ i, v.val (permutationCycleOf σ i) = d
      rw [← sum_cycleLength_mul σ v.val]
      exact v.property
    · intro i j h
      exact congrArg v.val (permutationCycleOf_eq_iff σ |>.mpr h)
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    rfl
  right_inv v := by
    apply Subtype.ext
    funext c
    obtain ⟨i, rfl⟩ := permutationCycleOf_surjective σ c
    rfl

variable (K : Type*) [CommRing K]

/-- The trace series of the action on the homogeneous polynomial spaces. -/
def homogeneousRenameTraceSeries : PowerSeries K :=
  PowerSeries.mk (fun d ↦ LinearMap.trace K (MvPolynomial.homogeneousSubmodule α K d)
    (homogeneousRename K d σ))

/-- The geometric series whose exponents are multiples of `m`. -/
def cycleGeometricSeries (m : ℕ) : PowerSeries K :=
  PowerSeries.mk (fun d ↦ if m ∣ d then 1 else 0)

@[simp]
theorem coeff_cycleGeometricSeries (m d : ℕ) :
    PowerSeries.coeff d (cycleGeometricSeries K m) = if m ∣ d then 1 else 0 :=
  PowerSeries.coeff_mk _ _

private theorem coeff_prod_cycleGeometricSeries {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ) :
    PowerSeries.coeff d (∏ i, cycleGeometricSeries K (w i)) =
      (Nat.card {v : ι → ℕ // ∑ i, w i * v i = d} : K) := by
  classical
  let s := (Finset.univ : Finset ι).finsuppAntidiag d
  let t := s.filter (fun a ↦ ∀ i, w i ∣ a i)
  have he : {v : ι → ℕ // ∑ i, w i * v i = d} ≃ t := by
    refine { toFun := fun v ↦ ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ w i * v.val i), ?_⟩
             invFun := fun a ↦ ⟨fun i ↦ a.val i / w i, ?_⟩
             left_inv := ?_
             right_inv := ?_ }
    · simp only [t, s, Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
      exact ⟨v.property, fun i ↦ dvd_mul_right _ _⟩
    · have hs := Finset.mem_filter.mp a.property
      have hsum := (Finset.mem_finsuppAntidiag.mp hs.1).1
      calc
        ∑ i, w i * (a.val i / w i) = ∑ i, a.val i :=
          Finset.sum_congr rfl (fun i _ ↦ Nat.mul_div_cancel' (hs.2 i))
        _ = d := hsum
    · intro v
      apply Subtype.ext
      funext i
      exact Nat.mul_div_cancel_left _ (hw i)
    · intro a
      apply Subtype.ext
      ext i
      exact Nat.mul_div_cancel' ((Finset.mem_filter.mp a.property).2 i)
  rw [PowerSeries.coeff_prod]
  simp only [coeff_cycleGeometricSeries, Fintype.prod_boole, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (t.card : K) = _
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The homogeneous polynomial trace series factors into one geometric series per cycle. -/
theorem homogeneousRenameTraceSeries_eq_prod :
    homogeneousRenameTraceSeries σ K = ∏ c, cycleGeometricSeries K (permutationCycleLength σ c) := by
  apply PowerSeries.ext
  intro d
  rw [homogeneousRenameTraceSeries, PowerSeries.coeff_mk, trace_homogeneousRename,
    coeff_prod_cycleGeometricSeries K _ (permutationCycleLength_pos σ),
    Nat.card_congr (fixedDegreeExponentCycleEquiv σ d)]

/-- A geometric cycle factor is the inverse of `1 - X ^ m` for a positive cycle length. -/
theorem one_sub_X_pow_mul_cycleGeometricSeries {m : ℕ} (hm : 0 < m) :
    (1 - PowerSeries.X ^ m) * cycleGeometricSeries K m = 1 := by
  apply PowerSeries.ext
  intro d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_cycleGeometricSeries,
    coeff_cycleGeometricSeries, PowerSeries.coeff_one]
  by_cases hmd : m ≤ d
  · have hd : d ≠ 0 := Nat.ne_of_gt (hm.trans_le hmd)
    have hdiv : m ∣ d - m ↔ m ∣ d := by
      constructor
      · intro h
        exact (Nat.sub_add_cancel hmd) ▸ Nat.dvd_add h (dvd_refl m)
      · intro h
        exact Nat.dvd_sub h (dvd_refl m)
    simp [hmd, hd, hdiv]
  · have hdiv : m ∣ d ↔ d = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ dvd_zero m⟩
      exact Nat.eq_zero_of_not_pos (fun hp ↦ hmd (Nat.le_of_dvd hp h))
    simp [hmd, hdiv]

/-- The product of the cycle denominators cancels the polynomial trace series. -/
theorem cycleFactors_mul_homogeneousRenameTraceSeries :
    (∏ c, (1 - PowerSeries.X ^ permutationCycleLength σ c)) *
      homogeneousRenameTraceSeries σ K = 1 := by
  rw [homogeneousRenameTraceSeries_eq_prod, ← Finset.prod_mul_distrib]
  simp only [one_sub_X_pow_mul_cycleGeometricSeries K (permutationCycleLength_pos σ _),
    Finset.prod_const_one]

end QtSelection.Geometry.Column
