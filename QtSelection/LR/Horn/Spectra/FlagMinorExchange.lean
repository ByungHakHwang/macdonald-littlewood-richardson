import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Exchange relation for adjacent flag minors

Fix the top rows of the first minor and the bottom rows of the second.
Shuffle the remaining rows between the two factors, keeping the two
prefixes of columns fixed. The signed sum vanishes when there are more
shuffled rows than columns of the first minor.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {R : Type*} [CommRing R] {a b c d : ℕ}

private def alternatingFixLeft {ι κ M : Type*} [AddCommMonoid M] [Module R M]
    (f : M [⋀^ι ⊕ κ]→ₗ[R] R) (x : ι → M) : M [⋀^κ]→ₗ[R] R := by
  classical
  exact {
    toFun := fun v ↦ f (Sum.elim x v)
    map_update_add' := fun v i y z ↦ by
      simp only [Sum.elim_update_right, f.map_update_add]
    map_update_smul' := fun v i s y ↦ by
      simp only [Sum.elim_update_right, f.map_update_smul]
    map_eq_zero_of_eq' := fun v i j h hne ↦
      f.map_eq_zero_of_eq (Sum.elim x v) (i := Sum.inr i) (j := Sum.inr j) h (Sum.inr_injective.ne hne) }

private def alternatingFixRight {ι κ M : Type*} [AddCommMonoid M] [Module R M]
    (f : M [⋀^ι ⊕ κ]→ₗ[R] R) (x : κ → M) : M [⋀^ι]→ₗ[R] R :=
  alternatingFixLeft (f.domDomCongr (Equiv.sumComm ι κ)) x

private theorem sumElim_comp_finSumFinEquiv_symm {m n : ℕ} {M : Type*} (x : Fin m → M) (y : Fin n → M) :
    Sum.elim x y ∘ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm = Fin.append x y := by
  apply (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective.injective_comp_right
  funext j
  cases j <;> simp

private def firstExchangeMap (x : Fin a → Fin (a + b) → R) :
    (Fin (a + b) → R) [⋀^Fin b]→ₗ[R] R :=
  alternatingFixLeft (Matrix.detRowAlternating.domDomCongr
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm) x

private def secondExchangeMap (h : c + d ≤ a + b) (y : Fin d → Fin (a + b) → R) :
    (Fin (a + b) → R) [⋀^Fin c]→ₗ[R] R :=
  let restrict : (Fin (a + b) → R) →ₗ[R] (Fin (c + d) → R) :=
    LinearMap.pi fun i ↦ LinearMap.proj (Fin.castLE h i)
  alternatingFixRight ((Matrix.detRowAlternating.compLinearMap restrict).domDomCongr
    (finSumFinEquiv : Fin c ⊕ Fin d ≃ Fin (c + d)).symm) y

private theorem firstExchangeMap_apply (x : Fin a → Fin (a + b) → R) (u : Fin b → Fin (a + b) → R) :
    firstExchangeMap x u = (Matrix.of (Fin.append x u)).det := by
  change Matrix.detRowAlternating (Sum.elim x u ∘ _) = _
  rw [sumElim_comp_finSumFinEquiv_symm]
  rfl

private theorem secondExchangeMap_apply (h : c + d ≤ a + b) (y : Fin d → Fin (a + b) → R)
    (v : Fin c → Fin (a + b) → R) : secondExchangeMap h y v =
      (Matrix.of fun i j ↦ Fin.append v y i (Fin.castLE h j)).det := by
  change Matrix.detRowAlternating
    (fun i j ↦ ((Sum.elim y v ∘ (Equiv.sumComm (Fin c) (Fin d))) ∘
      (finSumFinEquiv : Fin c ⊕ Fin d ≃ Fin (c + d)).symm) i (Fin.castLE h j)) = _
  have hcomp : Sum.elim y v ∘ Equiv.sumComm (Fin c) (Fin d) = Sum.elim v y := by
    funext i
    cases i <;> rfl
  rw [hcomp, sumElim_comp_finSumFinEquiv_symm]
  rfl

/-- One signed term of the adjacent-minor exchange. The quotient identifies
permutations that differ only by reordering rows within the two minors. -/
def flagMinorExchangeTerm (h : c + d ≤ a + b) (x : Fin a → Fin (a + b) → R)
    (y : Fin d → Fin (a + b) → R) (v : Fin b ⊕ Fin c → Fin (a + b) → R)
    (q : Equiv.Perm.ModSumCongr (Fin b) (Fin c)) : R :=
  LinearMap.mul' R R (AlternatingMap.domCoprod.summand (firstExchangeMap x) (secondExchangeMap h y) q v)

/-- The term represented by a permutation is the product of the two
row-shuffled minors with the permutation's sign. -/
theorem flagMinorExchangeTerm_mk (h : c + d ≤ a + b) (x : Fin a → Fin (a + b) → R)
    (y : Fin d → Fin (a + b) → R) (v : Fin b ⊕ Fin c → Fin (a + b) → R)
    (σ : Equiv.Perm (Fin b ⊕ Fin c)) :
    flagMinorExchangeTerm h x y v (Quotient.mk'' σ) = Equiv.Perm.sign σ •
      ((Matrix.of (Fin.append x (fun i ↦ v (σ (Sum.inl i))))).det *
        (Matrix.of fun i j ↦ Fin.append (fun k ↦ v (σ (Sum.inr k))) y i (Fin.castLE h j)).det) := by
  rw [flagMinorExchangeTerm, AlternatingMap.domCoprod.summand_mk'', smul_apply]
  simp only [Units.smul_def, map_zsmul, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    LinearMap.mul'_apply, AlternatingMap.coe_multilinearMap]
  rw [firstExchangeMap_apply, secondExchangeMap_apply]

/-- The shuffle relation vanishes because it alternates in more than
`a + b` vectors of the space of rows of length `a + b`. -/
theorem sum_flagMinorExchangeTerm_eq_zero (h : c + d ≤ a + b) (hcard : a + b < b + c)
    (x : Fin a → Fin (a + b) → R) (y : Fin d → Fin (a + b) → R)
    (v : Fin b ⊕ Fin c → Fin (a + b) → R) :
    ∑ q : Equiv.Perm.ModSumCongr (Fin b) (Fin c), flagMinorExchangeTerm h x y v q = 0 := by
  let A := (firstExchangeMap x).domCoprod (secondExchangeMap h y)
  have hA : A = 0 := by
    apply (Pi.basisFun R (Fin (a + b))).ext_alternating
    intro w hw
    have hc := Fintype.card_le_of_injective w hw
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    exact (hcard.not_ge hc).elim
  have hAv := congrArg (fun m : _ ↦ m v) hA
  have hz : A v = 0 := hAv
  have hsum := congrArg (LinearMap.mul' R R) hz
  simpa only [A, AlternatingMap.domCoprod_apply, sum_apply, map_sum, map_zero, flagMinorExchangeTerm] using hsum

end QtSelection.LR.Horn
