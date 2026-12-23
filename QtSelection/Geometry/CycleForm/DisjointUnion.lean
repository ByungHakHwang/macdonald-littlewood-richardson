import QtSelection.Geometry.CycleForm
import QtSelection.Geometry.DisjointUnion
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The cycle form of a disjoint union of embedded families
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

variable {ι κ R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Transporting an algebra together with its basis and coordinates
preserves the cycle form. -/
theorem formOfAlgebra_mapEquiv (e : A ≃ₐ[R] B) (D : Module.Basis ι R A) (x y : A) :
    formOfAlgebra (D.map e.toLinearEquiv) (e x) (e y) = formOfAlgebra D x y := by
  have h (a : A) :
      Algebra.leftMulMatrix (D.map e.toLinearEquiv) (e a) =
        Algebra.leftMulMatrix D a := by
    ext i j
    simp only [Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.map_apply]
    change D.repr (e.symm (e a * e (D j))) i = D.repr (a * D j) i
    rw [← map_mul, e.symm_apply_apply]
  rw [formOfAlgebra, formOfAlgebra, h x, h y]

/-- The cycle form of a product of two finite free algebras is the product of
their cycle forms. -/
theorem formOfAlgebra_prod (D : Module.Basis ι R A) (E : Module.Basis κ R B)
    (x x' : A) (y y' : B) :
    formOfAlgebra (D.prod E) (x, y) (x', y') =
      formOfAlgebra D x x' * formOfAlgebra E y y' := by
  have h (a : A) (b : B) :
      Algebra.leftMulMatrix (D.prod E) (a, b) =
        Matrix.fromBlocks (Algebra.leftMulMatrix D a) 0 0 (Algebra.leftMulMatrix E b) := by
    simp only [Algebra.leftMulMatrix_apply]
    have hMul : Algebra.lmul R (A × B) (a, b) =
        (Algebra.lmul R A a).prodMap (Algebra.lmul R B b) :=
      LinearMap.ext fun _ ↦ rfl
    rw [hMul, LinearMap.toMatrix_prodMap]
  simp only [formOfAlgebra, h, form_fromBlocks]

/-- Reindexing the basis relabels the matrices and preserves the cycle form. -/
theorem formOfAlgebra_reindex (D : Module.Basis ι R A) (e : ι ≃ κ) (x y : A) :
    formOfAlgebra (D.reindex e) x y = formOfAlgebra D x y := by
  have h (a : A) : Algebra.leftMulMatrix (D.reindex e) a =
      Matrix.reindex e e (Algebra.leftMulMatrix D a) := by
    ext i j
    simp [Algebra.leftMulMatrix_eq_repr_mul, Matrix.reindex]
  simp only [formOfAlgebra, h, form]
  change (Matrix.reindex e e
    (pencil (Algebra.leftMulMatrix D x) (Algebra.leftMulMatrix D y))).charpoly = _
  exact Matrix.charpoly_reindex _ _

/-- The cycle form does not depend on the basis or its index type. -/
theorem formOfAlgebra_eq_of_frames (D : Module.Basis ι R A) (E : Module.Basis κ R A) (x y : A) :
    formOfAlgebra D x y = formOfAlgebra E x y := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · let e : κ ≃ ι := Fintype.equivOfCardEq
      ((Module.finrank_eq_card_basis E).symm.trans (Module.finrank_eq_card_basis D))
    rw [formOfAlgebra_eq D (E.reindex e), formOfAlgebra_reindex]

/-- Taking the actual embedded disjoint union adds cycles, over arbitrary
coefficients and in any chosen frame of its quotient. -/
theorem formOfAlgebra_disjointUnion (I J : Ideal A) (h : IsCoprime I J)
    (D : Module.Basis ι R (A ⧸ I)) (E : Module.Basis κ R (A ⧸ J))
    {τ : Type*} [Fintype τ] [DecidableEq τ] (F : Module.Basis τ R (A ⧸ I ⊓ J))
    (x y : A) :
    formOfAlgebra F (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) =
      formOfAlgebra D (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) *
        formOfAlgebra E (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y) := by
  let e := disjointUnionAlgEquiv (R := R) I J h
  let xU := Ideal.Quotient.mk (I ⊓ J) x
  let yU := Ideal.Quotient.mk (I ⊓ J) y
  have he := formOfAlgebra_mapEquiv e.symm (D.prod E) (e xU) (e yU)
  rw [e.symm_apply_apply, e.symm_apply_apply] at he
  change formOfAlgebra (disjointUnionBasis h D E) xU yU = _ at he
  rw [formOfAlgebra_eq_of_frames F (disjointUnionBasis h D E), he]
  change formOfAlgebra (D.prod E)
      (disjointUnionAlgEquiv (R := R) I J h (Ideal.Quotient.mk (I ⊓ J) x))
      (disjointUnionAlgEquiv (R := R) I J h (Ideal.Quotient.mk (I ⊓ J) y)) = _
  rw [disjointUnionAlgEquiv_mk, disjointUnionAlgEquiv_mk, formOfAlgebra_prod]

end QtSelection.Geometry.CycleForm
