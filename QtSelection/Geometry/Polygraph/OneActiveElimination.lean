import QtSelection.Geometry.Polygraph.OneActiveArrangementDecomposition
import QtSelection.Geometry.Polygraph.SpecialArrangementRankTwo
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Elimination with one two-label cluster

In the split coordinate ring, an outside horizontal monomial needs a
vertical factor only for a permitted outside label absent from its support.
The remaining degree of a relation comes from the two-label elimination
ideal. This gives bounded relations for the entire split arrangement ideal.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

section PolynomialCuts

variable (W α : Type*) [CommRing W] [DecidableEq α]

local notation "P" => MvPolynomial (α × Bool) W
local notation "x" j:max => (MvPolynomial.X (j, false) : P)
local notation "y" j:max => (MvPolynomial.X (j, true) : P)

/-- At an outside label the horizontal coordinate vanishes and the new
vertical coordinate equals the original vertical coordinate. -/
def outsideSpecialSectionIdeal (j : α) : Ideal (Polynomial P) :=
  Ideal.span {Polynomial.C (x j), Polynomial.X - Polynomial.C (y j)}

/-- The split special arrangement over the permitted outside labels. -/
def outsideSpecialRelationIdeal (T : Finset α) : Ideal (Polynomial P) :=
  ⨅ j : T, outsideSpecialSectionIdeal W α j.val

/-- Among the permitted outside labels, only these coordinates need a
vertical factor for the given monomial. -/
def outsideMissingLabels (T : Finset α) (d : (α × Bool) →₀ ℕ) : Finset α :=
  T.filter fun j ↦ d (j, false) = 0

omit [DecidableEq α] in
private theorem outsideLinearFactor_natDegree_le (j : α) :
    (Polynomial.X - Polynomial.C (y j)).natDegree ≤ 1 := by
  exact (Polynomial.natDegree_sub_le _ _).trans <| max_le Polynomial.natDegree_X_le
    (by simp)

/-- An outside monomial is a leading coefficient after using exactly the
vertical factors for its missing labels. -/
theorem monomial_mem_outsideSpecial_partialEliminationIdeal (T : Finset α)
    (d : (α × Bool) →₀ ℕ) :
    monomial d (1 : W) ∈ partialEliminationIdeal (outsideSpecialRelationIdeal W α T)
      ((outsideMissingLabels α T d).card + 1) := by
  classical
  let S := outsideMissingLabels α T d
  let f (j : α) : Polynomial P := Polynomial.X - Polynomial.C (y j)
  let p : Polynomial P := Polynomial.C (monomial d 1) * ∏ j ∈ S, f j
  have hDeg : (∏ j ∈ S, f j).natDegree ≤ S.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Polynomial.natDegree_prod_le S f).trans
        (Finset.sum_le_sum (fun j _ ↦ outsideLinearFactor_natDegree_le W α j :
          ∀ j ∈ S, (f j).natDegree ≤ 1))
  have hCoeff : (∏ j ∈ S, f j).coeff S.card = 1 := by
    simpa [f, Polynomial.coeff_sub] using
      (Polynomial.coeff_prod_of_natDegree_le S f 1 (fun j _ ↦ outsideLinearFactor_natDegree_le W α j))
  apply mem_partialEliminationIdeal_succ.mpr
  refine ⟨p, Ideal.mem_iInf.mpr ?_, (Polynomial.natDegree_C_mul_le _ _).trans hDeg, ?_⟩
  · intro j
    let J := outsideSpecialSectionIdeal W α j.val
    by_cases hj : j.val ∈ S
    · have hf : f j.val ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      exact J.mem_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f hj) _) hf
    · have hd : d (j.val, false) ≠ 0 := fun h ↦ hj (Finset.mem_filter.mpr ⟨j.property, h⟩)
      have hx : Polynomial.C (x j.val) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
      have hDvd : Polynomial.C (x j.val) ∣ Polynomial.C (monomial d (1 : W)) :=
        map_dvd Polynomial.C (X_dvd_monomial.mpr (Or.inr hd))
      exact J.mem_of_dvd (dvd_mul_of_dvd_left hDvd _) hx
  · change (Polynomial.C (monomial d 1) * ∏ j ∈ S, f j).coeff S.card = _
    rw [Polynomial.coeff_C_mul, hCoeff, mul_one]

end PolynomialCuts

section Split

variable (K : Type*) [Field K] (α β κ : Type*) [DecidableEq α]
variable (h : β → α) (oldOutside : Finset β) (oldInside : Finset κ)

local notation "W" => CoordinateRing K (Fin 2) κ
local notation "P" => MvPolynomial (α × Bool) W
local notation "T" o:max => (Finset.toLeft o \ oldOutside.image h)
local notation "J" o:max => specialArrangementIdeal K (Fin 2) κ (Finset.toRight o) oldInside

/-- The two parts of the special arrangement on a split component. -/
def oneActiveSpecialRelationIdeal (original : Finset (α ⊕ Fin 2)) : Ideal (Polynomial P) :=
  outsideSpecialRelationIdeal W α (T original) ⊓
    (J original).map (Polynomial.mapRingHom (MvPolynomial.C : W →+* P))

private theorem coeff_mem_oneActiveArrangementDecomposition
    (m : ℕ) (original : Finset (α ⊕ Fin 2)) {p : P}
    (hp : p ∈ oneActiveArrangementDecomposition K α (Fin 2) β κ h oldOutside oldInside m original)
    (d : (α × Bool) →₀ ℕ) :
    p.coeff d ∈ arrangementIdeal K (Fin 2) κ (m - (outsideMissingLabels α (T original) d).card)
      original.toRight oldInside := by
  let S := outsideMissingLabels α (T original) d
  have hS (j : α) (hj : j ∈ S) : j ∈ original.toLeft ∧ j ∉ oldOutside.image h ∧ d (j, false) = 0 := by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hj
    exact ⟨(Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2, hb⟩
  let s : OneActiveOutsideCuts α (Fin 2) β h oldOutside original :=
    ⟨S, fun j hj ↦ (hS j hj).1, Finset.disjoint_left.mpr (fun j hj ↦ (hS j hj).2.1)⟩
  have hCut := Ideal.mem_iInf.mp hp s
  apply (mem_polynomialVariableIdeal_sup_coeff_iff W (α × Bool) _ _ p).mp hCut d
  rintro ⟨j, b⟩ hj
  obtain ⟨hjs, hb⟩ := (mem_outsideHorizontalVariables α S j b).mp hj
  subst b
  exact (hS j hjs).2.2

omit [DecidableEq α] in
private theorem mapCoeff_mem_partialEliminationIdeal {I : Ideal (Polynomial W)} (d : ℕ) {a : W}
    (ha : a ∈ partialEliminationIdeal I (d + 1)) :
    (MvPolynomial.C a : P) ∈ partialEliminationIdeal (R := P)
      (I.map (Polynomial.mapRingHom (MvPolynomial.C : W →+* P))) (d + 1) := by
  obtain ⟨f, hf, hd, hcoeff⟩ := mem_partialEliminationIdeal_succ.mp ha
  exact mem_partialEliminationIdeal_succ.mpr ⟨f.map MvPolynomial.C,
    Ideal.mem_map_of_mem _ hf, Polynomial.natDegree_map_le.trans hd, by rw [Polynomial.coeff_map, hcoeff]⟩

/-- The split arrangement ideal is contained in the bounded leading
coefficients of the split special arrangement. The rank-two formula
supplies the active part of the witness for each monomial. -/
theorem oneActiveArrangementDecomposition_le_partialEliminationIdeal (m : ℕ)
    (original : Finset (α ⊕ Fin 2)) :
    oneActiveArrangementDecomposition K α (Fin 2) β κ h oldOutside oldInside m original ≤
      partialEliminationIdeal (R := P)
        (oneActiveSpecialRelationIdeal K α β κ h oldOutside oldInside original) m := by
  classical
  intro p hp
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro d _
  let s := (outsideMissingLabels α (T original) d).card
  have hc := coeff_mem_oneActiveArrangementDecomposition K α β κ h oldOutside oldInside m original hp d
  change p.coeff d ∈ arrangementIdeal K (Fin 2) κ (m - s) original.toRight oldInside at hc
  by_cases hs : m ≤ s
  · rw [Nat.sub_eq_zero_of_le hs, arrangementIdeal_zero, Ideal.mem_bot] at hc
    rw [hc, MvPolynomial.monomial_zero]
    exact Ideal.zero_mem _
  · let e := m - s - 1
    have hm : e + 1 = m - s := by omega
    have ht : s + e + 1 = m := by omega
    have h₀ := monomial_mem_outsideSpecial_partialEliminationIdeal W α (T original) d
    have h₁ : p.coeff d ∈ partialEliminationIdeal (J original) (e + 1) := by
      rw [hm, specialArrangement_partialEliminationIdeal_eq_rankTwo]
      exact hc
    have h₂ := mapCoeff_mem_partialEliminationIdeal (α := α) (K := K) (κ := κ) e h₁
    have hprod := partialEliminationIdeal_mul_le_inf_succ
      (outsideSpecialRelationIdeal W α (T original))
      ((J original).map (Polynomial.mapRingHom (MvPolynomial.C : W →+* P))) s e
      (Ideal.mul_mem_mul h₀ h₂)
    rw [ht, ← oneActiveSpecialRelationIdeal, mul_comm, MvPolynomial.C_mul_monomial, mul_one] at hprod
    exact hprod

end Split

end QtSelection.Geometry.Polygraph
