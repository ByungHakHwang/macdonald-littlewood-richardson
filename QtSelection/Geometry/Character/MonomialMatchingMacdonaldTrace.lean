import QtSelection.Geometry.Character.MonomialPolynomialTorEuler

/-!
# The actual matching sign Euler character and the stable Macdonald coefficient
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication QtSelection.Macdonald

set_option quotPrecheck false

set_option hygiene false
local notation "ND" => (D.card + E.card)
local notation "sizes" => (And.intro hD (And.intro hE hL))
local notation "h" => Nat.add_pos_left hn m
local notation "posD" => (hD.symm ▸ hn)
local notation "family" => (fun t : Role ↦ match t with
  | .left => D
  | .right => E
  | .output => L)
local notation "qUnit" => Units.map (RingHom.toMonoidHom l) (Units.mk0 qParameter qParameter_ne_zero)
local notation "tUnit" => Units.map (RingHom.toMonoidHom l) (Units.mk0 tParameter tParameter_ne_zero)
local notation "a" => (qUnit)⁻¹⁻¹
local notation "b" => (tUnit)⁻¹
local notation "normalized" => (-1 : QTField) ^ ND *
  (tParameter⁻¹) ^ (ND + diagramNStatistic D + diagramNStatistic E + diagramNStatistic L) *
  diagramLowerProduct D * diagramLowerProduct E * diagramUpperProduct L * stableStructureCoeff D E L
set_option hygiene true

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D E L : YoungDiagram) (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m)

variable (hn : 0 < n) (hm : 0 < m)

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]

variable (l : QTField →+* K)

/-- With Haiman flatness the actual monomial matching sign Tor Euler trace
is the oriented Macdonald coefficient times its diagram hook factors. -/
theorem monomialMatchingSignEulerTrace_eq_mapped_structureCoeff :
    monomialMatchingSignEulerTrace K D E L hD hE hL hn hm a b (2 * (n + m)) = l normalized := by
  have hFlat {d : ℕ} (hd : d = n ∨ d = m ∨ d = n + m) :
      ∀ hd' : 0 < d, Flat (isospectralToHilbert K hd') := by
    rcases hd with rfl | rfl | rfl <;> intro _ <;> infer_instance
  rw [← monomialPolynomialTorEulerTrace_eq_matchingSignEulerTrace, inv_inv]
  exact monomialPolynomialTorEulerTraceAllLengths_eq_mapped_structureCoeff K D E L hD hE hL l
    (hFlat (Or.inl hD)) (hFlat (Or.inr (Or.inl hE))) (hFlat (Or.inr (Or.inr hL)))

include l in
/-- Nonvanishing of the stable Macdonald coefficient places the actual
monomial point in the graph closure. -/
theorem exists_graphMonomialPointLift_of_stableStructureCoeff_ne_zero
    (hSocle : punctualOrderedFiberSocleOne K) (hCoeff : stableStructureCoeff D E L ≠ 0) :
    ∃ z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm h,
      z ≫ Scheme.Hom.imageι (globalUnionGraphMap K hn hm h) = globalGraphMonomialPoint K (family) hn hm sizes := by
  apply exists_graphMonomialPointLift_of_matchingSignEulerTrace_ne_zero K D E L hD hE hL hn hm a b
    hSocle (2 * (n + m))
  rw [monomialMatchingSignEulerTrace_eq_mapped_structureCoeff K D E L hD hE hL hn hm l]
  refine (map_ne_zero l).mpr ?_
  simp only [mul_ne_zero_iff, and_assoc]
  exact ⟨pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero),
    pow_ne_zero _ (inv_ne_zero tParameter_ne_zero),
    diagramLowerProduct_ne_zero D, diagramLowerProduct_ne_zero E,
    diagramUpperProduct_ne_zero L, hCoeff⟩

include l in
/-- LR positivity places the actual monomial point in the graph closure. -/
theorem exists_graphMonomialPointLift_of_lrCoefficient_pos
    (hSocle : punctualOrderedFiberSocleOne K) (hLR : 0 < LR.coefficient D E L) :
    ∃ z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm h,
      z ≫ Scheme.Hom.imageι (globalUnionGraphMap K hn hm h) = globalGraphMonomialPoint K (family) hn hm sizes :=
  exists_graphMonomialPointLift_of_stableStructureCoeff_ne_zero K D E L hD hE hL hn hm l hSocle
    (stableStructureCoeff_ne_zero_of_lrCoefficient_pos D E L hLR)

end QtSelection.Geometry.Character
