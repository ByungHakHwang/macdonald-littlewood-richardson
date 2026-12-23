import QtSelection.Geometry.Polygraph.VerticalGenericFiber
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Homogeneous horizontal polynomials on the separated sections
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "F" => FractionRing (VerticalRing K ι)

/-- The space of degree-`d` horizontal polynomials on every separated section. -/
abbrev SectionDegree (d : ℕ) := (κ → ι) → MvPolynomial.homogeneousSubmodule ι F d

/-- The degree-`d` exponents form the finite antidiagonal on the original labels. -/
def horizontalExponentEquiv (d : ℕ) [Fintype ι] [DecidableEq ι] :
    {e : ι →₀ ℕ // e.degree = d} ≃ (Finset.univ.finsuppAntidiag d : Finset (ι →₀ ℕ)) :=
  Equiv.subtypeEquivRight fun e ↦ by
    rw [Finset.mem_finsuppAntidiag']
    exact (and_iff_left (Finset.subset_univ _)).symm

/-- The monomial basis of the degree-`d` horizontal polynomial space. -/
def horizontalHomogeneousMonomialBasis (d : ℕ) :
    Module.Basis {e : ι →₀ ℕ // e.degree = d} F (MvPolynomial.homogeneousSubmodule ι F d) :=
  (MvPolynomial.basisRestrictSupport F {e | e.degree = d}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported ι F d).symm)

@[simp]
theorem horizontalHomogeneousMonomialBasis_apply (d : ℕ) (e : {e : ι →₀ ℕ // e.degree = d}) :
    ((horizontalHomogeneousMonomialBasis K ι d e : homogeneousSubmodule ι F d) :
      MvPolynomial ι F) = monomial e.val 1 := by
  classical
  let p : homogeneousSubmodule ι F d := ⟨monomial e.val 1, isHomogeneous_monomial 1 e.property⟩
  suffices h : horizontalHomogeneousMonomialBasis K ι d e = p from congrArg Subtype.val h
  rw [Module.Basis.apply_eq_iff]
  ext e'
  change (monomial e.val (1 : F)).coeff e'.val = Finsupp.single e 1 e'
  simp [coeff_monomial, Finsupp.single_apply, Subtype.ext_iff]

variable [Fintype ι] [Fintype κ]

/-- The degree-`d` separated fibre has one horizontal monomial basis for each assignment. -/
theorem sectionDegree_finrank (d : ℕ) :
    Module.finrank F (SectionDegree K ι κ d) =
      (Fintype.card ι ^ Fintype.card κ) * (Fintype.card ι).multichoose d := by
  classical
  let e := horizontalExponentEquiv ι d
  let : Fintype {e : ι →₀ ℕ // e.degree = d} := Fintype.ofEquiv _ e.symm
  let b := horizontalHomogeneousMonomialBasis K ι d
  let : Module.Free F (MvPolynomial.homogeneousSubmodule ι F d) := Module.Free.of_basis b
  let : Module.Finite F (MvPolynomial.homogeneousSubmodule ι F d) := Module.Finite.of_basis b
  have h := Module.finrank_eq_card_basis b
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose,
    Finset.card_univ] at h
  calc
    Module.finrank F (SectionDegree K ι κ d) =
      ∑ _f : (κ → ι), Module.finrank F (homogeneousSubmodule ι F d) :=
        Module.finrank_pi_fintype F (M := fun _ : κ → ι ↦ ↥(homogeneousSubmodule ι F d))
    _ = _ := by
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fun]

end QtSelection.Geometry.Polygraph
