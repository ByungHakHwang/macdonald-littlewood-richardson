import QtSelection.LR.SchurCauchyMixed
import QtSelection.LR.Horn.Spectra.FlagTableauCharacter
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Complex.Basic

/-!
# Cauchy dimension of homogeneous matrix polynomials

The degree-`d` term of the ordinary Schur Cauchy identity counts degree-`d`
monomials when all alphabet variables equal one. This gives the sum
of squared flag minor dimensions in the polynomial matrix space.
-/

noncomputable section

open Module MvPolynomial TauCeti

namespace QtSelection.LR.Horn

private abbrev MatrixVariables (n : ℕ) := Fin n × Fin n

private abbrev MatrixExponentSet (n d : ℕ) : Finset (MatrixVariables n →₀ ℕ) :=
  Finset.univ.finsuppAntidiag d

private theorem card_matrixExponentSet_eq_sum_sq_tableaux (n d : ℕ) :
    (MatrixExponentSet n d).card =
      ∑ μ : d.Partition, (Nat.card (BoundedSSYT n (YoungDiagram.ofPartition μ)))^2 := by
  let ev : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* ℂ := MvPolynomial.eval fun _ ↦ 1
  have hEq := congrArg ev (coeff_schurCauchySeries (R := ℂ) n n d)
  rw [← PowerSeries.coeff_map] at hEq
  simp only [schurCauchySeries, map_prod, map_schurCauchyFactor, map_mul, map_sum] at hEq
  have hX (i : Fin n ⊕ Fin n) : ev (MvPolynomial.X i) = 1 := by simp [ev]
  have hProd : (∏ _i : Fin n, ∏ _j : Fin n, schurCauchyFactor (1 : ℂ)) =
      ∏ _ij : MatrixVariables n, schurCauchyFactor (1 : ℂ) := by
    rw [Fintype.prod_prod_type]
  simp only [hX, one_mul] at hEq
  rw [hProd, PowerSeries.coeff_prod] at hEq
  simp only [schurCauchyFactor, PowerSeries.coeff_mk, one_pow, Finset.prod_const_one,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hEq
  have hEval {m : ℕ} (f : Fin m → Fin n ⊕ Fin n) (μ : YoungDiagram) :
      ev (MvPolynomial.rename f (diagramSchurPoly m ℂ μ)) = Nat.card (BoundedSSYT m μ) := by
    change MvPolynomial.eval (fun _ ↦ (1 : ℂ)) (MvPolynomial.rename f _) = _
    rw [MvPolynomial.eval_rename]
    exact eval_one_diagramSchurPoly_eq_card_boundedSSYT m μ
  simp only [hEval, ← pow_two] at hEq
  exact_mod_cast hEq

private theorem finrank_homogeneousMatrixPolynomial_eq_card (n d : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (MatrixVariables n) ℂ d) = (MatrixExponentSet n d).card := by
  classical
  let equivDegree : {e : MatrixVariables n →₀ ℕ // e.degree = d} ≃ MatrixExponentSet n d :=
    Equiv.subtypeEquivRight fun e ↦ by
      rw [Finset.mem_finsuppAntidiag']
      exact (and_iff_left (Finset.subset_univ _)).symm
  let b := (basisRestrictSupport ℂ {e : MatrixVariables n →₀ ℕ | e.degree = d}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (MatrixVariables n) ℂ d).symm)
  rw [Module.finrank_eq_nat_card_basis b]
  change Nat.card {e : MatrixVariables n →₀ ℕ // e.degree = d} = _
  rw [Nat.card_congr equivDegree, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The homogeneous matrix polynomial dimension is the sum of squared
numbers of bounded tableaux over every partition of its degree. -/
theorem finrank_homogeneousMatrixPolynomial_eq_sum_sq_tableaux (n d : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin n × Fin n) ℂ d) =
      ∑ μ : d.Partition, (Nat.card (BoundedSSYT n (YoungDiagram.ofPartition μ)))^2 :=
  (finrank_homogeneousMatrixPolynomial_eq_card n d).trans (card_matrixExponentSet_eq_sum_sq_tableaux n d)

/-- Equivalently, sum only the diagrams fitting the alphabet and use
the dimensions of the corresponding actual flag minor spans. -/
theorem finrank_homogeneousMatrixPolynomial_eq_sum_sq_flagMinorSpan (n d : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin n × Fin n) ℂ d) =
      ∑ μ : {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n},
        (Module.finrank ℂ (flagMinorSpan ℂ μ.property))^2 := by
  classical
  let P (μ : d.Partition) := (YoungDiagram.ofPartition μ).colLen 0 ≤ n
  let f (μ : d.Partition) := (Nat.card (BoundedSSYT n (YoungDiagram.ofPartition μ)))^2
  rw [finrank_homogeneousMatrixPolynomial_eq_sum_sq_tableaux]
  calc
    (∑ μ : d.Partition, f μ) = ∑ μ ∈ Finset.univ.filter P, f μ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro μ _ hμ
      have hTall : n < (YoungDiagram.ofPartition μ).colLen 0 :=
        lt_of_not_ge (fun h ↦ hμ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ,h⟩))
      change (Nat.card (BoundedSSYT n (YoungDiagram.ofPartition μ))) ^ 2 = 0
      have hzero : Fintype.card (BoundedSSYT n (YoungDiagram.ofPartition μ)) = 0 :=
        Fintype.card_eq_zero_iff.mpr (BoundedSSYT.isEmpty_of_lt_colLen hTall)
      rw [Nat.card_eq_fintype_card, hzero, zero_pow (by decide)]
    _ = ∑ μ : {μ : d.Partition // P μ}, f μ.val := Finset.sum_subtype _ (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro μ _
      rw [Module.finrank_eq_nat_card_basis (flagTableauBasis ℂ μ.property)]

end QtSelection.LR.Horn
