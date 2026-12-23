import Mathlib.RingTheory.AdjoinRoot

/-!
# The universal algebra of ordered polynomial roots

The quotient imposes equality between the given polynomial and the product
of its ordered linear factors, coefficient by coefficient.
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] {n : ℕ}

/-- The monic polynomial formed from an ordered list of roots. -/
def splittingProduct (x : Fin n → A) : A[X] := ∏ i, (X - C (x i))

theorem splittingProduct_map (g : A →+* B) (x : Fin n → A) :
    (splittingProduct x).map g = splittingProduct (g ∘ x) := by
  change mapRingHom g (splittingProduct x) = _
  simp [splittingProduct, map_prod]

theorem splittingProduct_succ (x : Fin (n + 1) → A) :
    splittingProduct x = (X - C (x 0)) * splittingProduct (fun i : Fin n ↦ x i.succ) :=
  Fin.prod_univ_succ _

private def splittingRelations (n : ℕ) (p : R[X]) : (MvPolynomial (Fin n) R)[X] :=
  p.map MvPolynomial.C - splittingProduct (MvPolynomial.X (R := R) (σ := Fin n))

/-- The ideal of coefficient relations for an ordered factorization. -/
def splittingIdeal (n : ℕ) (p : R[X]) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range (splittingRelations n p).coeff)

/-- The universal algebra of `n` ordered roots of a polynomial. -/
abbrev SplittingAlgebra (n : ℕ) (p : R[X]) := MvPolynomial (Fin n) R ⧸ splittingIdeal n p

/-- The ordered roots in the universal algebra. -/
def splittingCoordinate (p : R[X]) (i : Fin n) : SplittingAlgebra n p :=
  Ideal.Quotient.mk (splittingIdeal n p) (MvPolynomial.X i)

private theorem splittingRelations_map_aeval [Algebra R A] (p : R[X]) (x : Fin n → A) :
    (splittingRelations n p).map (MvPolynomial.aeval x).toRingHom =
      p.map (algebraMap R A) - splittingProduct x := by
  have hConst : (MvPolynomial.aeval x).toRingHom.comp MvPolynomial.C = algebraMap R A :=
    RingHom.ext (MvPolynomial.aeval_C x)
  rw [splittingRelations, Polynomial.map_sub, Polynomial.map_map, hConst, splittingProduct_map]
  congr 1
  apply congrArg splittingProduct
  funext i
  exact MvPolynomial.aeval_X x i

/-- The ordered universal roots split the original polynomial. -/
theorem map_eq_splittingProduct_coordinate (n : ℕ) (p : R[X]) :
    p.map (algebraMap R (SplittingAlgebra n p)) = splittingProduct (splittingCoordinate p) := by
  let q := Ideal.Quotient.mkₐ R (splittingIdeal n p)
  have hEval : MvPolynomial.aeval (splittingCoordinate (n := n) p) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  have hZero : (splittingRelations n p).map q.toRingHom = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))
  rw [← hEval, splittingRelations_map_aeval] at hZero
  exact sub_eq_zero.mp hZero

/-- Evaluation on any ordered splitting descends through the universal algebra. -/
def splittingLift [Algebra R A] (p : R[X]) (x : Fin n → A)
    (hx : p.map (algebraMap R A) = splittingProduct x) : SplittingAlgebra n p →ₐ[R] A :=
  Ideal.Quotient.liftₐ (splittingIdeal n p) (MvPolynomial.aeval x)
    (fun _ hm ↦ (Ideal.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      change (MvPolynomial.aeval x).toRingHom ((splittingRelations n p).coeff k) = 0
      rw [← Polynomial.coeff_map, splittingRelations_map_aeval, hx,
        sub_self, Polynomial.coeff_zero]) hm : _ ∈ RingHom.ker (MvPolynomial.aeval x).toRingHom))

@[simp]
theorem splittingLift_coordinate [Algebra R A] (p : R[X]) (x : Fin n → A)
    (hx : p.map (algebraMap R A) = splittingProduct x) (i : Fin n) :
    splittingLift p x hx (splittingCoordinate p i) = x i :=
  MvPolynomial.aeval_X x i

/-- Algebra homomorphisms from the universal splitting algebra are determined by the roots. -/
theorem splittingAlgHom_ext [Algebra R A] {p : R[X]} {g h : SplittingAlgebra n p →ₐ[R] A}
    (he : ∀ i, g (splittingCoordinate p i) = h (splittingCoordinate p i)) : g = h := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact he

end QtSelection.Geometry.Column
