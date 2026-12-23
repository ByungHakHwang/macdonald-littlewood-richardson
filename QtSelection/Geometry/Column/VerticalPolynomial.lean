import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ScaleGrading

/-!
# Project ordered polynomials onto the vertical variables

Killing the horizontal variables annihilates every positive horizontal degree.
The vertical renaming gives a section of this projection and realizes every
homogeneous polynomial of degree `d` as a polynomial of bidegree `(0,d)`.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

/-- Include a variable at the vertical coordinate of the same label. -/
def verticalPolynomialVariable {n : ℕ} (i : Fin n) : OrderedLabel.{u} n × Bool :=
  (Equiv.ulift.symm i, true)

theorem verticalPolynomialVariable_injective {n : ℕ} :
    Function.Injective (verticalPolynomialVariable.{u} (n := n)) := by
  intro i j h
  have hij := congrArg (fun v : OrderedLabel.{u} n × Bool ↦ v.1.down) h
  exact hij

variable (K : Type u) [CommRing K] (n : ℕ)

/-- The subalgebra of vertical variables, embedded by renaming. -/
def verticalPolynomialInclusion : MvPolynomial (Fin n) K →ₐ[K] OrderedCoordinateRing K n :=
  MvPolynomial.rename (verticalPolynomialVariable (n := n))

/-- Set the horizontal variables to zero and retain the vertical variables. -/
def verticalPolynomialProjection : OrderedCoordinateRing K n →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.killCompl (verticalPolynomialVariable_injective (n := n))

@[simp]
theorem verticalPolynomialProjection_inclusion (p : MvPolynomial (Fin n) K) :
    verticalPolynomialProjection K n (verticalPolynomialInclusion K n p) = p :=
  MvPolynomial.killCompl_rename_app verticalPolynomialVariable_injective p

@[simp]
theorem verticalPolynomialProjection_X_false (i : OrderedLabel.{u} n) :
    verticalPolynomialProjection K n (X (i, false)) = 0 := by
  have h : (i, false) ∉ Set.range (verticalPolynomialVariable (n := n)) := by
    rintro ⟨j, hj⟩
    have hFalse : true = false := congrArg Prod.snd hj
    cases hFalse
  rw [verticalPolynomialProjection, MvPolynomial.killCompl, aeval_X, dite_eq_right h]

@[simp]
theorem verticalPolynomialProjection_X_true (i : OrderedLabel.{u} n) :
    verticalPolynomialProjection K n (X (i, true)) = X i.down := by
  have hvar : verticalPolynomialVariable.{u} i.down = (i, true) := by
    cases i
    rfl
  have h := verticalPolynomialProjection_inclusion K n (X i.down)
  rw [verticalPolynomialInclusion, rename_X, hvar] at h
  exact h

private theorem verticalPolynomial_mapDomain_weight (e : Fin n →₀ ℕ) :
    Finsupp.weight (orderedVariableBidegree.{u} (n := n))
      (e.mapDomain (verticalPolynomialVariable.{u} (n := n))) = (0, e.degree) := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun v : OrderedLabel.{u} n × Bool ↦ fun k : ℕ ↦ k • orderedVariableBidegree v)
    (fun _ ↦ zero_nsmul _) (fun _ a b ↦ add_nsmul _ a b)]
  apply Prod.ext
  · simp [Finsupp.sum, Prod.fst_sum, verticalPolynomialVariable, orderedVariableBidegree]
  · simp [Finsupp.sum, Prod.snd_sum, verticalPolynomialVariable, orderedVariableBidegree,
      Finsupp.degree_apply]

local notation "Bidegree" => weightedHomogeneousSubmodule K (orderedVariableBidegree (n := n))

/-- The projection annihilates the entire component of positive horizontal degree. -/
theorem verticalPolynomialProjection_eq_zero_of_pos_horizontal {h d : ℕ} (hh : 0 < h)
    {p : OrderedCoordinateRing K n} (hp : p ∈ Bidegree (h, d)) :
    verticalPolynomialProjection K n p = 0 := by
  apply MvPolynomial.ext
  intro e
  change (verticalPolynomialProjection K n p).coeff e = 0
  rw [verticalPolynomialProjection, coeff_killCompl]
  by_contra he
  have hweight := hp he
  rw [verticalPolynomial_mapDomain_weight n] at hweight
  exact (Nat.ne_of_gt hh) (congrArg Prod.fst hweight).symm

/-- Projecting from horizontal degree zero preserves the ordinary vertical degree. -/
theorem verticalPolynomialProjection_mem_homogeneous {d : ℕ}
    {p : OrderedCoordinateRing K n} (hp : p ∈ Bidegree (0, d)) :
    verticalPolynomialProjection K n p ∈ homogeneousSubmodule (Fin n) K d := by
  intro e he
  change Finsupp.weight (fun _ : Fin n ↦ (1 : ℕ)) e = d
  rw [← Finsupp.degree_eq_weight_one]
  rw [verticalPolynomialProjection, coeff_killCompl] at he
  have hweight := hp he
  rw [verticalPolynomial_mapDomain_weight n] at hweight
  exact congrArg Prod.snd hweight

/-- The vertical section takes homogeneous degree `d` to bidegree `(0,d)`. -/
theorem verticalPolynomialInclusion_mem_bidegree {d : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p ∈ homogeneousSubmodule (Fin n) K d) :
    verticalPolynomialInclusion K n p ∈ Bidegree (0, d) := by
  classical
  change p.IsHomogeneous d at hp
  rw [p.as_sum, map_sum]
  apply (Bidegree (0, d)).sum_mem
  intro e he
  rw [verticalPolynomialInclusion, rename_monomial]
  apply isWeightedHomogeneous_monomial
  rw [verticalPolynomial_mapDomain_weight n]
  have hweight : Finsupp.weight (fun _ : Fin n ↦ (1 : ℕ)) e = d := hp (mem_support_iff.mp he)
  rw [← Finsupp.degree_eq_weight_one] at hweight
  rw [hweight]

/-- The projection takes a component with positive horizontal degree to zero. -/
theorem map_weightedHomogeneousSubmodule_pos_horizontal (h d : ℕ) (hh : 0 < h) :
    (Bidegree (h, d)).map (verticalPolynomialProjection K n).toLinearMap = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨p, hp, rfl⟩
  change verticalPolynomialProjection K n p = 0
  exact verticalPolynomialProjection_eq_zero_of_pos_horizontal K n hh hp

/-- The projection maps bidegree `(0,d)` onto the ordinary homogeneous component of degree `d`. -/
theorem map_weightedHomogeneousSubmodule_zero_horizontal (d : ℕ) :
    (Bidegree (0, d)).map (verticalPolynomialProjection K n).toLinearMap =
      homogeneousSubmodule (Fin n) K d := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact verticalPolynomialProjection_mem_homogeneous K n hq
  · intro hp
    exact ⟨verticalPolynomialInclusion K n p, verticalPolynomialInclusion_mem_bidegree K n hp,
      verticalPolynomialProjection_inclusion K n p⟩

end QtSelection.Geometry.Column
