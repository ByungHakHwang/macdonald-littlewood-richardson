import QtSelection.Geometry.Polygraph.OneActiveArrangementDecomposition
import QtSelection.Geometry.Polygraph.RankTwoLowerSetBasis

/-!
# Reducedness of sums of the arrangement ideals in a single active pair
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (α β κ : Type*) [DecidableEq α] [DecidableEq β]
  [LinearOrder κ] [Fintype κ]
variable (h : β → α)

local notation "W" => CoordinateRing K (Fin 2) κ
local notation "P" => MvPolynomial (α × Bool) W
local notation "V" => VerticalRing K (Fin 2)
local notation "outer" old:max original:max => OneActiveOutsideCuts α (Fin 2) β h old original
local notation "decomp" m:max original:max l:max r:max =>
  oneActiveArrangementDecomposition K α (Fin 2) β κ h l r m original

omit [Fintype κ] [DecidableEq β] in
/-- The outside and active cuts in Haiman's equation (100) use one subset of the
polynomial basis associated with the increasing active labels. -/
theorem oneActiveArrangementDecomposition_eq_basisSubsetSpan {l : ℕ}
    (d : κ ≃o Fin l) (m : ℕ) (original : Finset (α ⊕ Fin 2))
    (outside : Finset β) (inside : Finset κ)
    (ho : IsLowerSet (original.toRight : Set (Fin 2))) (hi : IsLowerSet (inside : Set κ)) :
    ∃ s, (decomp m original outside inside).restrictScalars V =
      basisSubsetSpan (polynomialCoefficientBasis W (α × Bool) (RankTwo.lowerSetCanonicalBasis K d)) s := by
  let L := outer outside original
  let V₀ (x : L) := (outsideHorizontalVariables α x.val : Set (α × Bool))
  let I (x : L) := arrangementIdeal K (Fin 2) κ (m - x.val.card) original.toRight inside
  let b := RankTwo.lowerSetCanonicalBasis K d
  let J (x : L) := polynomialVariableIdeal W (α × Bool) (V₀ x) ⊔ (I x).map (C : W →+* P)
  have h (x : L) : ∃ s, (J x).restrictScalars V =
      basisSubsetSpan (polynomialCoefficientBasis W (α × Bool) b) s :=
    exists_basisSubsetSpan_polynomialVariableIdeal_sup_coeff W (α × Bool) b (V₀ x) (I x) _
      (RankTwo.arrangementIdeal_eq_span_lowerSetCanonicalBasis K d _ _ _ ho hi)
  choose s hs using h
  exact ⟨⋂ x, s x, restrictScalars_ideal_iInf_eq_basisSubsetSpan W (α × Bool)
    (polynomialCoefficientBasis W (α × Bool) b) J s hs⟩

omit [DecidableEq β] in
/-- The sum of two decomposed ideals is reduced whenever the active original
and added subsets are initial segments in fixed orders. -/
theorem oneActiveArrangementDecomposition_sup_isRadical
    (m₁ m₂ : ℕ) (original₁ original₂ : Finset (α ⊕ Fin 2))
    (outside₁ outside₂ : Finset β) (inside₁ inside₂ : Finset κ)
    (ho₁ : IsLowerSet (original₁.toRight : Set (Fin 2)))
    (ho₂ : IsLowerSet (original₂.toRight : Set (Fin 2)))
    (hi₁ : IsLowerSet (inside₁ : Set κ)) (hi₂ : IsLowerSet (inside₂ : Set κ)) :
    ((decomp m₁ original₁ outside₁ inside₁) ⊔ (decomp m₂ original₂ outside₂ inside₂)).IsRadical := by
  let l := Fintype.card κ
  let d := (Fintype.orderIsoFinOfCardEq κ (rfl : Fintype.card κ = l)).symm
  let b := RankTwo.lowerSetCanonicalBasis K d
  let L := outer outside₁ original₁
  let M := outer outside₂ original₂
  let s (x : L) := (outsideHorizontalVariables α x.val : Set (α × Bool))
  let t (y : M) := (outsideHorizontalVariables α y.val : Set (α × Bool))
  let I (x : L) := arrangementIdeal K (Fin 2) κ (m₁ - x.val.card) original₁.toRight inside₁
  let J (y : M) := arrangementIdeal K (Fin 2) κ (m₂ - y.val.card) original₂.toRight inside₂
  let u (x : L) := RankTwo.arrangementSelected l (m₁ - x.val.card) original₁.toRight.card inside₁.card
  let v (y : M) := RankTwo.arrangementSelected l (m₂ - y.val.card) original₂.toRight.card inside₂.card
  have hI (x : L) : (I x).restrictScalars V = basisSubsetSpan b (u x) :=
    RankTwo.arrangementIdeal_eq_span_lowerSetCanonicalBasis K d _ _ _ ho₁ hi₁
  have hJ (y : M) : (J y).restrictScalars V = basisSubsetSpan b (v y) :=
    RankTwo.arrangementIdeal_eq_span_lowerSetCanonicalBasis K d _ _ _ ho₂ hi₂
  change ((⨅ x, polynomialVariableIdeal W (α × Bool) (s x) ⊔ (I x).map (C : W →+* P)) ⊔
    (⨅ y, polynomialVariableIdeal W (α × Bool) (t y) ⊔ (J y).map (C : W →+* P))).IsRadical
  rw [polynomialVariableIdeal_sup_coeff_iInf_sup_iInf W (α × Bool) b s t I J u v hI hJ]
  apply Ideal.isRadical_iInf
  intro p
  exact polynomialVariableIdeal_sup_coeff_isRadical W (α × Bool) _ _
    (RankTwo.lowerSetArrangementIdeal_sup_isRadical K d _ _ _ _ _ _ ho₁ ho₂ hi₁ hi₂)

end QtSelection.Geometry.Polygraph
