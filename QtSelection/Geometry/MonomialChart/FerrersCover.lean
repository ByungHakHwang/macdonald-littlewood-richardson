import QtSelection.Geometry.MonomialChart.StandardBasis
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Ferrers bases at field-valued points

Every finite-dimensional quotient of the plane over a field has a basis
given by the monomials of a Young diagram. The row coordinate measures the
exponent of y and the column coordinate measures that of x.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open MvPolynomial
open QuadraticChart (Plane PlaneVar)

private def planeVarEquiv : PlaneVar ≃ Fin 2 where
  toFun
    | .x => 0
    | .y => 1
  invFun i := if i = 0 then .x else .y
  left_inv i := by cases i <;> rfl
  right_inv i := by
    rcases i with ⟨i, hi⟩
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> rfl

/-- A lexicographic monomial order for the two coordinate variables. -/
def planeOrder : MonomialOrder PlaneVar := by
  letI : LinearOrder PlaneVar := LinearOrder.lift' planeVarEquiv planeVarEquiv.injective
  exact MonomialOrder.lex

private theorem x_ne_y : PlaneVar.x ≠ PlaneVar.y := by
  intro h
  cases h

/-- Identify plane exponents with zero-based Ferrers row and column coordinates. -/
def exponentCoordinates : (PlaneVar →₀ ℕ) ≃ ℕ × ℕ where
  toFun d := (d .y, d .x)
  invFun c := Finsupp.single .y c.1 + Finsupp.single .x c.2
  left_inv d := by
    ext v
    cases v <;> simp [Finsupp.add_apply, x_ne_y, Ne.symm x_ne_y]
  right_inv c := by
    rcases c with ⟨i, j⟩
    simp [Finsupp.add_apply, x_ne_y, Ne.symm x_ne_y]

theorem exponentCoordinates_symm_mono : Monotone exponentCoordinates.symm := by
  intro c d h v
  cases v
  · simpa [exponentCoordinates, Finsupp.add_apply, x_ne_y] using h.2
  · simpa [exponentCoordinates, Finsupp.add_apply, Ne.symm x_ne_y] using h.1

variable {K : Type*} [Field K]

theorem word_swap_eq_monomial (c : ℕ × ℕ) :
    word (R := K) c.swap = monomial (exponentCoordinates.symm c) 1 := by
  unfold word
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  exact congrArg (fun e : PlaneVar →₀ ℕ => monomial e (1 : K)) (add_comm _ _)

variable (I : Ideal (Plane (R := K)))

/-- The positions of the standard monomials in row-column coordinates. -/
def ferrersCells : Set (ℕ × ℕ) :=
  {c | IsStandard planeOrder I (exponentCoordinates.symm c)}

private def ferrersCellsEquiv : ↥(ferrersCells I) ≃ Standard planeOrder I where
  toFun c := ⟨exponentCoordinates.symm c.val, c.prop⟩
  invFun a := ⟨exponentCoordinates a.val, by
    change IsStandard planeOrder I (exponentCoordinates.symm (exponentCoordinates a.val))
    rw [Equiv.symm_apply_apply]
    exact a.prop⟩
  left_inv c := Subtype.ext (Equiv.apply_symm_apply _ _)
  right_inv a := Subtype.ext (Equiv.symm_apply_apply _ _)

private theorem ferrersCells_finite [Module.Finite K (Plane (R := K) ⧸ I)] :
    (ferrersCells I).Finite := by
  let : Finite (Standard planeOrder I) := (standardMonomial_linearIndependent planeOrder I).finite
  let : Finite ↥(ferrersCells I) := Finite.of_equiv _ (ferrersCellsEquiv I).symm
  exact Set.toFinite _

/-- The finite Ferrers diagram of the standard monomials of the plane quotient. -/
def ferrersDiagram [Module.Finite K (Plane (R := K) ⧸ I)] : YoungDiagram where
  cells := (ferrersCells_finite I).toFinset
  isLowerSet := by
    intro c d h hd
    apply (Set.Finite.mem_toFinset _).mpr
    exact isStandard_downward _ _ (exponentCoordinates_symm_mono h)
      ((Set.Finite.mem_toFinset _).mp hd)

theorem mem_ferrersDiagram_iff [Module.Finite K (Plane (R := K) ⧸ I)] (c : ℕ × ℕ) :
    c ∈ (ferrersDiagram I).cells ↔ c ∈ ferrersCells I :=
  Set.Finite.mem_toFinset (ferrersCells_finite I)

private def ferrersIndexEquiv [Module.Finite K (Plane (R := K) ⧸ I)] :
    ↥(ferrersDiagram I).cells ≃ Standard planeOrder I :=
  (Equiv.subtypeEquivRight (mem_ferrersDiagram_iff I)).trans (ferrersCellsEquiv I)

/-- The quotient basis indexed by the cells of its Ferrers diagram. -/
def ferrersBasis [Module.Finite K (Plane (R := K) ⧸ I)] :
    Module.Basis ↥(ferrersDiagram I).cells K (Plane (R := K) ⧸ I) :=
  (standardBasis planeOrder I).reindex (ferrersIndexEquiv I).symm

theorem ferrersBasis_apply [Module.Finite K (Plane (R := K) ⧸ I)]
    (c : ↥(ferrersDiagram I).cells) :
    ferrersBasis I c = Ideal.Quotient.mk I (word c.val.swap) := by
  rw [ferrersBasis, Module.Basis.reindex_apply, Equiv.symm_symm, standardBasis_apply]
  change Ideal.Quotient.mk I (monomial (exponentCoordinates.symm c.val) 1) = _
  rw [word_swap_eq_monomial]

theorem ferrersDiagram_card [Module.Finite K (Plane (R := K) ⧸ I)] :
    (ferrersDiagram I).card = Module.finrank K (Plane (R := K) ⧸ I) := by
  simpa [YoungDiagram.card] using (Module.finrank_eq_card_basis (ferrersBasis I)).symm

/-- Every finite plane quotient over a field lies in a Ferrers monomial chart. -/
theorem exists_ferrers_basis [Module.Finite K (Plane (R := K) ⧸ I)] :
    ∃ D : YoungDiagram, D.card = Module.finrank K (Plane (R := K) ⧸ I) ∧
      HasMonomialBasis (fun c : ↥D.cells => c.val.swap) I :=
  ⟨ferrersDiagram I, ferrersDiagram_card I, ferrersBasis I, ferrersBasis_apply I⟩

theorem origin_mem_ferrersDiagram [Module.Finite K (Plane (R := K) ⧸ I)]
    (h : 0 < Module.finrank K (Plane (R := K) ⧸ I)) :
    (0, 0) ∈ (ferrersDiagram I).cells := by
  have hp : 0 < (ferrersDiagram I).card := ferrersDiagram_card I ▸ h
  obtain ⟨⟨i, j⟩, hj⟩ := Finset.card_pos.mp hp
  exact (ferrersDiagram I).up_left_mem (Nat.zero_le i) (Nat.zero_le j) hj

end QtSelection.Geometry.MonomialChart
