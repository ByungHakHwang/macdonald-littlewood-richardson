import QtSelection.Geometry.Column.TanisakiOrbitFunctionTrace
import QtSelection.Geometry.Column.PolynomialTraceCycleType
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Fixed orbit assignments in terms of permutation cycles

A row assignment fixed by a permutation is constant on each cycle.
The row multiplicity is therefore the sum of the lengths of the cycles
assigned to that row.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

variable (μ : YoungDiagram) {H : ℕ} (σ : Equiv.Perm (OrderedLabel.{u} μ.card))

/-- Assign entire cycles to rows, counting their lengths toward the row multiplicity. -/
abbrev TanisakiOrbitCycleAssignment (H : ℕ) :=
  {f : PermutationCycle σ → Fin H //
    ∀ j, ∑ c ∈ Finset.univ.filter (fun c ↦ f c = j), permutationCycleLength σ c = μ.rowLen j}

instance tanisakiOrbitCycleAssignment_fintype (H : ℕ) :
    Fintype (TanisakiOrbitCycleAssignment μ σ H) := Fintype.ofFinite _

private theorem card_row_of_cycleAssignment (f : PermutationCycle σ → Fin H) (j : Fin H) :
    (Finset.univ.filter fun i ↦ f (permutationCycleOf σ i) = j).card =
      ∑ c ∈ Finset.univ.filter (fun c ↦ f c = j), permutationCycleLength σ c := by
  rw [Finset.sum_filter]
  have h := sum_cycleLength_mul σ (fun c ↦ if f c = j then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_boole, Nat.cast_id] using h.symm

private theorem orbitAssignment_constant_on_cycles
    (a : Function.fixedPoints (tanisakiOrbitRelabel μ (H := H) σ.symm))
    {i j : OrderedLabel.{u} μ.card} (h : σ.SameCycle i j) :
    a.val.val i = a.val.val j := by
  have hfix := (tanisakiOrbitRelabel_symm_fixed_iff μ σ a.val).mp a.property
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hfix]
    exact ih

/-- Fixed labelled assignments are exactly assignments of whole cycles with
the prescribed row multiplicities. -/
def fixedTanisakiOrbitEquivCycleAssignment :
    Function.fixedPoints (tanisakiOrbitRelabel μ (H := H) σ.symm) ≃
      TanisakiOrbitCycleAssignment μ σ H where
  toFun a := by
    let f : PermutationCycle σ → Fin H :=
      Quotient.lift (s := Equiv.Perm.SameCycle.setoid σ) a.val.val
        (fun _ _ h ↦ orbitAssignment_constant_on_cycles μ σ a h)
    refine ⟨f, fun j ↦ ?_⟩
    rw [← card_row_of_cycleAssignment μ σ f j]
    exact a.val.property j
  invFun f := by
    let a : TanisakiOrbit.{u} μ H :=
      ⟨f.val ∘ permutationCycleOf σ, fun j ↦
        (card_row_of_cycleAssignment μ σ f.val j).trans (f.property j)⟩
    refine ⟨a, (tanisakiOrbitRelabel_symm_fixed_iff μ σ a).mpr fun i ↦ ?_⟩
    have h : σ.SameCycle i (σ i) := ⟨1, by simp⟩
    exact congrArg f.val ((permutationCycleOf_eq_iff σ).mpr h).symm
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv f := by
    apply Subtype.ext
    funext c
    obtain ⟨i, rfl⟩ := permutationCycleOf_surjective σ c
    rfl

/-- The trace can be counted by distributing cycle lengths among the rows. -/
theorem trace_tanisakiOrbitFunctionsRelabel_eq_card_cycleAssignment (K : Type u) [Field K] :
    LinearMap.trace K (TanisakiOrbit.{u} μ H → K) (tanisakiOrbitFunctionsRelabel K μ σ) =
      (Fintype.card (TanisakiOrbitCycleAssignment μ σ H) : K) := by
  rw [trace_tanisakiOrbitFunctionsRelabel,
    Fintype.card_congr (fixedTanisakiOrbitEquivCycleAssignment μ σ)]

/-- The exponent vector given by the row lengths of the diagram. -/
def tanisakiOrbitRowExponent (μ : YoungDiagram) (H : ℕ) : Fin H →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ μ.rowLen j

private theorem cycleAssignment_exponent_eq_iff
    (f : PermutationCycle σ → Fin H) :
    (∑ c : PermutationCycle σ, Finsupp.single (f c) (permutationCycleLength σ c)) =
      tanisakiOrbitRowExponent μ H ↔
    ∀ j, ∑ c ∈ Finset.univ.filter (fun c ↦ f c = j), permutationCycleLength σ c = μ.rowLen j := by
  classical
  constructor
  · intro h j
    have h' := DFunLike.congr_fun h j
    simpa only [tanisakiOrbitRowExponent, Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.finsetSum_apply, Finset.sum_filter, Finsupp.single_apply] using h'
  · intro h
    ext j
    simpa only [tanisakiOrbitRowExponent, Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.finsetSum_apply, Finset.sum_filter, Finsupp.single_apply] using h j

/-- The orbit trace is the row-multiplicity coefficient of the product
of power sums indexed by all permutation cycles. -/
theorem trace_tanisakiOrbitFunctionsRelabel_eq_coeff_cycleProduct (K : Type u) [Field K] :
    LinearMap.trace K (TanisakiOrbit.{u} μ H → K) (tanisakiOrbitFunctionsRelabel K μ σ) =
      (∏ c : PermutationCycle σ, ∑ j : Fin H,
        (X j : MvPolynomial (Fin H) K) ^ permutationCycleLength σ c).coeff
          (tanisakiOrbitRowExponent μ H) := by
  classical
  rw [trace_tanisakiOrbitFunctionsRelabel_eq_card_cycleAssignment, Fintype.prod_sum]
  simp_rw [X_pow_eq_monomial, ← monomial_sum_one]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, cycleAssignment_exponent_eq_iff]
  rw [Finset.sum_boole]
  exact congrArg (fun n : ℕ ↦ (n : K)) (Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _))

/-- The orbit trace is the designated coefficient of the power-sum
polynomial of the permutation partition. The parts may be expressed at
any equal total degree. -/
theorem trace_tanisakiOrbitFunctionsRelabel_eq_coeff_psumPart (K : Type u) [Field K]
    {d : ℕ} (p : d.Partition) (hp : p.parts = σ.partition.parts) :
    LinearMap.trace K (TanisakiOrbit.{u} μ H → K) (tanisakiOrbitFunctionsRelabel K μ σ) =
      (psumPart (Fin H) K p).coeff (tanisakiOrbitRowExponent μ H) := by
  rw [trace_tanisakiOrbitFunctionsRelabel_eq_coeff_cycleProduct, psumPart, hp,
    ← prod_permutationCycleLength_eq_partition σ (psum (Fin H) K)]
  rfl

end QtSelection.Geometry.Column
