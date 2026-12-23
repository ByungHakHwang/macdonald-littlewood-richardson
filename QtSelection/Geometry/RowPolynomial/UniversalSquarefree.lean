import QtSelection.Geometry.RowPolynomial
import QtSelection.Geometry.RowPolynomial.SeparableSpecialization
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Universal row factors and their squarefree generic specialization

The independent coefficients of the monic adjacent factors form a polynomial
ring. Specializing the factors to products of distinct linear polynomials
gives a separable first row, so the first row is also separable after any
injective map into a characteristic-zero field.
-/

open scoped Polynomial

universe u v

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open Polynomial

variable (R : Type u) [CommRing R] {height : ℕ} (deg : Fin height → ℕ)

/-- Independent nonleading coefficients of all adjacent factors. -/
abbrev RowFactorCoefficientRing := MvPolynomial (Σ i, Fin (deg i)) R

private def rowFactorVariable (i : Fin height) (j : Fin (deg i)) : Σ i, Fin (deg i) :=
  ⟨i, j⟩

/-- The universal adjacent factor of the specified degree. -/
def universalAdjacentFactor (i : Fin height) :
    Polynomial.MonicDegreeEq (RowFactorCoefficientRing R deg) (deg i) :=
  (Polynomial.MonicDegreeEq.freeMonic R (deg i)).map
    (MvPolynomial.rename (rowFactorVariable deg i)).toRingHom

/-- The universal row chart with these degrees of the adjacent factors. -/
def universalRows : RowPolynomials (RowFactorCoefficientRing R deg) height :=
  RowPolynomials.ofFactors fun i ↦ ⟨(universalAdjacentFactor R deg i).val,
    (universalAdjacentFactor R deg i).monic⟩

variable {R} {T : Type v} [CommRing T] [Algebra R T]

/-- Substituting the coefficients of monic factors defines the parameter map. -/
def evaluateRowFactors (p : ∀ i : Fin height, Polynomial.MonicDegreeEq T (deg i)) :
    RowFactorCoefficientRing R deg →ₐ[R] T :=
  MvPolynomial.aeval (fun i ↦ (p i.1).val.coeff i.2.val)

@[simp]
theorem map_universalAdjacentFactor (p : ∀ i : Fin height, Polynomial.MonicDegreeEq T (deg i))
    (i : Fin height) :
    (universalAdjacentFactor R deg i).val.map (evaluateRowFactors deg p).toRingHom = (p i).val := by
  let w := MvPolynomial.mapEquivMonic R T (deg i)
  have h : (evaluateRowFactors deg p).comp (MvPolynomial.rename (rowFactorVariable deg i)) =
      w.symm (p i) := by
    apply MvPolynomial.algHom_ext
    intro j
    change ((evaluateRowFactors deg p).comp (MvPolynomial.rename (rowFactorVariable deg i)))
      (MvPolynomial.X j) = MvPolynomial.aeval (fun k : Fin (deg i) ↦ (p i).val.coeff k)
      (MvPolynomial.X j)
    simp [evaluateRowFactors, rowFactorVariable]
  rw [universalAdjacentFactor]
  change ((Polynomial.freeMonic R (deg i)).map
      (MvPolynomial.rename (rowFactorVariable deg i)).toRingHom).map
      (evaluateRowFactors deg p).toRingHom = _
  rw [Polynomial.map_map]
  change (Polynomial.freeMonic R (deg i)).map
    ((evaluateRowFactors deg p).comp (MvPolynomial.rename (rowFactorVariable deg i))).toRingHom = _
  rw [h]
  exact congrArg Subtype.val (w.apply_symm_apply (p i))

/-- The coefficient map takes the universal row chain to the one built from
the supplied monic factors. -/
theorem map_universalRows (p : ∀ i : Fin height, Polynomial.MonicDegreeEq T (deg i)) :
    (universalRows R deg).map (evaluateRowFactors deg p).toRingHom =
      RowPolynomials.ofFactors (fun i ↦ ⟨(p i).val, (p i).monic⟩) := by
  apply RowPolynomials.ext
  funext i
  change (∏ j ∈ Finset.Ico i height, factorAt
      (fun k ↦ ⟨(universalAdjacentFactor R deg k).val, (universalAdjacentFactor R deg k).monic⟩) j).map
    (evaluateRowFactors deg p).toRingHom =
      ∏ j ∈ Finset.Ico i height, factorAt (fun k ↦ ⟨(p k).val, (p k).monic⟩) j
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).2
  simpa only [factorAt, dite_eq_left hj'] using map_universalAdjacentFactor deg p ⟨j, hj'⟩

private theorem ofFactors_polynomial_zero (p : Fin height → {f : Polynomial R // f.Monic}) :
    (RowPolynomials.ofFactors p).polynomial 0 = ∏ i : Fin height, (p i).val := by
  change (∏ i ∈ Finset.Ico 0 height, factorAt p i) = _
  rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [factorAt, i.isLt]

section Generic

variable (k : Type u) [Field k] [CharZero k]

private theorem exists_separable_first_row_specialization :
    ∃ φ : RowFactorCoefficientRing k deg →ₐ[k] k,
      ((universalRows k deg).polynomial 0).map φ.toRingHom |>.Separable := by
  classical
  let z (i : Σ j : Fin height, Fin (deg j)) : k := (Fintype.equivFin _ i).val
  have hz : Function.Injective z :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin _).injective)
  let q (i : Fin height) : Polynomial k := ∏ j : Fin (deg i), (X - C (z ⟨i, j⟩))
  have hq (i : Fin height) : (q i).Monic := monic_prod_X_sub_C _ _
  have hd (i : Fin height) : (q i).natDegree = deg i := by
    dsimp only [q]
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  let p (i : Fin height) : MonicDegreeEq k (deg i) :=
    ⟨q i, ⟨by rw [← hd i]; exact (hq i).coeff_natDegree,
      fun m hm ↦ coeff_eq_zero_of_natDegree_lt (by simpa only [hd] using hm)⟩⟩
  refine ⟨evaluateRowFactors deg p, ?_⟩
  change ((universalRows k deg).map (evaluateRowFactors deg p).toRingHom).polynomial 0 |>.Separable
  rw [map_universalRows, ofFactors_polynomial_zero]
  change Separable (∏ i : Fin height, ∏ j : Fin (deg i), (X - C (z ⟨i, j⟩)))
  rw [← Fintype.prod_sigma' (fun (i : Fin height) (j : Fin (deg i)) ↦ X - C (z ⟨i, j⟩))]
  exact separable_prod_X_sub_C_iff.mpr hz

/-- The universal first row remains separable after every injective extension
to a characteristic-zero field, in particular into an algebraic closure of
the fraction field of the parameter ring. -/
theorem universalRows_first_row_separable_map {K : Type*} [Field K] [CharZero K]
    (ψ : RowFactorCoefficientRing k deg →+* K) (hψ : Function.Injective ψ) :
    (((universalRows k deg).polynomial 0).map ψ).Separable := by
  obtain ⟨φ, hφ⟩ := exists_separable_first_row_specialization deg k
  exact Polynomial.separable_map_of_monic_of_separable_specialization
    ((universalRows k deg).monic 0) φ.toRingHom ψ hψ hφ

end Generic

end QtSelection.Geometry.RowPolynomials
