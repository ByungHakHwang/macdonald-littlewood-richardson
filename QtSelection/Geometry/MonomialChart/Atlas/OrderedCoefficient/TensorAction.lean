import QtSelection.Geometry.DeterminantLaw.TensorMatrix
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Invariants

/-!
# Tensor evaluation of ordered plane coordinates

For a pair of commuting matrices, each point label acts by the two matrices
in its own tensor slot. Relabelling points in the polynomial agrees with
permuting the tensor slots of its action, so every invariant acts equivariantly.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.MonomialChart.Atlas

open DeterminantLaw

private def aevalCommuting (S : Type*) [CommRing S] {A σ : Type*} [Semiring A] [Algebra S A]
    (v : σ → A) (hv : ∀ i j, Commute (v i) (v j)) : MvPolynomial σ S →ₐ[S] A := by
  let B := Algebra.adjoin S (Set.range v)
  letI : IsMulCommutative B := Algebra.isMulCommutative_adjoin S (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hv i j)
  let semiringB : Semiring B := inferInstance
  letI : CommSemiring B := { semiringB with mul_comm := mul_comm' }
  exact B.val.comp (MvPolynomial.aeval (fun i ↦ ⟨v i, Algebra.subset_adjoin (Set.mem_range_self i)⟩))

@[simp]
private theorem aevalCommuting_X (S : Type*) [CommRing S] {A σ : Type*} [Semiring A] [Algebra S A]
    (v : σ → A) (hv : ∀ i j, Commute (v i) (v j)) (i : σ) :
    aevalCommuting S v hv (MvPolynomial.X i) = v i := by
  simp [aevalCommuting]

universe u v w

variable (S : Type u) [CommRing S] {R : Type w} [CommRing R] [Algebra S R]
variable {n : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- A polynomial in the ordered coordinates acts by substitution of the corresponding
coordinate multiplication matrix into each tensor slot. -/
def orderedTensorAction (x y : Matrix ι ι R) (hxy : Commute x y) :
    OrderedCoordinateRing S n →ₐ[S] Matrix (OrderedLabel.{u} n → ι) (OrderedLabel.{u} n → ι) R :=
  aevalCommuting S (fun i : OrderedLabel.{u} n × Bool ↦
    slotMatrix i.1 (if i.2 then y else x)) (by
      rintro ⟨i, b⟩ ⟨j, c⟩
      by_cases hij : i = j
      · subst j
        have hb : Commute (if b then y else x) (if c then y else x) := by
          cases b <;> cases c
          · exact Commute.refl x
          · exact hxy
          · exact hxy.symm
          · exact Commute.refl y
        exact slotMatrix_commute_of_commute i hb
      · exact slotMatrix_commute_of_ne hij _ _)

@[simp]
theorem orderedTensorAction_X (x y : Matrix ι ι R) (hxy : Commute x y)
    (i : OrderedLabel.{u} n) (b : Bool) :
    orderedTensorAction S x y hxy (MvPolynomial.X (i, b)) =
      slotMatrix i (if b then y else x) := by
  rw [orderedTensorAction, aevalCommuting_X]

/-- Relabelling an ordered polynomial gives the same evaluation as permuting the
row and column tensor slots. -/
theorem orderedTensorAction_relabel (x y : Matrix ι ι R) (hxy : Commute x y)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (Matrix.reindexAlgEquiv S R (tensorSlotEquiv σ ι)).toAlgHom.comp
        (orderedTensorAction S x y hxy) =
      (orderedTensorAction S x y hxy).comp
        (MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2))) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
  change Matrix.reindex (tensorSlotEquiv σ ι) (tensorSlotEquiv σ ι)
    (orderedTensorAction S x y hxy (MvPolynomial.X (i, b))) =
    orderedTensorAction S x y hxy (MvPolynomial.X (σ i, b))
  rw [orderedTensorAction_X, orderedTensorAction_X, reindex_slotMatrix]

/-- The matrix of an invariant polynomial is unchanged by any simultaneous tensor
slot reindexing. -/
theorem reindex_orderedTensorAction_of_invariant (x y : Matrix ι ι R) (hxy : Commute x y)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) {p : OrderedCoordinateRing S n}
    (hp : p ∈ orderedInvariantSubalgebra S n) :
    Matrix.reindex (tensorSlotEquiv σ ι) (tensorSlotEquiv σ ι)
      (orderedTensorAction S x y hxy p) = orderedTensorAction S x y hxy p := by
  have h := DFunLike.congr_fun (orderedTensorAction_relabel S x y hxy σ) p
  change Matrix.reindex (tensorSlotEquiv σ ι) (tensorSlotEquiv σ ι)
    (orderedTensorAction S x y hxy p) = orderedTensorAction S x y hxy
      (MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) p) at h
  exact h.trans (congrArg (orderedTensorAction S x y hxy) (hp σ))

/-- An invariant polynomial acts by a matrix that commutes with the tensor slot permutations
on vectors. -/
theorem orderedTensorAction_mulVec_invariant (x y : Matrix ι ι R) (hxy : Commute x y)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) {p : OrderedCoordinateRing S n}
    (hp : p ∈ orderedInvariantSubalgebra S n) (z : (OrderedLabel.{u} n → ι) → R) :
    (orderedTensorAction S x y hxy p) *ᵥ (z ∘ (tensorSlotEquiv σ ι).symm) =
      ((orderedTensorAction S x y hxy p) *ᵥ z) ∘ (tensorSlotEquiv σ ι).symm := by
  let e := tensorSlotEquiv σ ι
  let A := orderedTensorAction S x y hxy p
  have hfixed : Matrix.reindex e e A = A :=
    reindex_orderedTensorAction_of_invariant S x y hxy σ hp
  have hz : (z ∘ e.symm) ∘ e.symm.symm = z := by
    funext i
    simp [Function.comp_def]
  calc
    A *ᵥ (z ∘ e.symm) = (Matrix.reindex e e A) *ᵥ (z ∘ e.symm) := by rw [hfixed]
    _ = (A *ᵥ z) ∘ e.symm := by
      change A.submatrix e.symm e.symm *ᵥ (z ∘ e.symm) = _
      rw [Matrix.submatrix_mulVec_equiv, hz]

end QtSelection.Geometry.MonomialChart.Atlas
