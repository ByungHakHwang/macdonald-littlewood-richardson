import QtSelection.Geometry.RowPolynomial.Shifted
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineFamilies

/-!
# Monomial row sums on the union graph

The input centres start at zero and the affine parameter. The output
has the product of the input row polynomials. After inverting the
parameter this is a disjoint union, so the whole family factors through
the schematic graph closure. At zero the output diagram is the row sum.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart.Atlas

universe u

variable (k : Type u) [Field k] (lam mu : YoungDiagram)
  (hlam : 0 < lam.card) (hmu : 0 < mu.card)

local notation "t" => (Polynomial.X : Polynomial k)
local notation "rnk" => Nat.add_pos_left hlam mu.card

/-- The family with input centres (0,t) and rowwise product output lies
on the schematic union graph over the whole parameter line. -/
theorem exists_shifted_family_factor_globalUnionGraphClosure :
    ∃ p : Spec (CommRingCat.of (Polynomial k)) ⟶ globalUnionGraphClosure k hlam hmu rnk,
      p ≫ (globalUnionGraphMap k hlam hmu rnk).imageι =
        familyTriplePoint (S := k) hlam hmu rnk
          ((atCentre (Polynomial k) 0 lam).namedFamily (length_atCentre (Polynomial k) 0 lam))
          ((atCentre (Polynomial k) t mu).namedFamily (length_atCentre (Polynomial k) t mu))
          ((productAtCentres (Polynomial k) 0 t lam mu).namedFamily
            (length_productAtCentres (Polynomial k) 0 t lam mu)) := by
  let F := (atCentre (Polynomial k) 0 lam).namedFamily (length_atCentre (Polynomial k) 0 lam)
  let G := (atCentre (Polynomial k) t mu).namedFamily (length_atCentre (Polynomial k) t mu)
  let H := (productAtCentres (Polynomial k) 0 t lam mu).namedFamily
    (length_productAtCentres (Polynomial k) 0 t lam mu)
  let A := Localization.Away t
  let _ : IsDomain A := Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : Algebra k A := ((algebraMap (Polynomial k) A).comp (algebraMap k (Polynomial k))).toAlgebra
  let a : Polynomial k →ₐ[k] A :=
    { __ := algebraMap (Polynomial k) A, commutes' := fun _ ↦ rfl }
  let b := a t
  have hb : IsUnit ((0 : A) - b) := by
    rw [zero_sub]
    exact (IsLocalization.Away.algebraMap_isUnit t).neg
  let L := atCentre A 0 lam
  let M := atCentre A b mu
  let lLen := length_atCentre A 0 lam
  let mLen := length_atCentre A b mu
  let F' := L.namedFamily lLen
  let G' := M.namedFamily mLen
  have hc : IsCoprime F'.ideal G'.ideal := coprime_namedFamily_atCentre A 0 b lam mu hb
  obtain ⟨q, hq⟩ := exists_familyTriplePoint_factor_disjointUnion (S := k) hlam hmu rnk
    F' G' (L.rowFerrersIndex lLen) (M.rowFerrersIndex mLen)
    (L.hasMonomialBasis_namedFamily lLen) (M.hasMonomialBasis_namedFamily mLen) hc
  have hF : F.baseChange a.toRingHom = F' := by
    simpa only [map_zero] using namedFamily_atCentre_baseChange a.toRingHom (0 : Polynomial k) lam
  have hG : G.baseChange a.toRingHom = G' :=
    namedFamily_atCentre_baseChange a.toRingHom t mu
  have hH : H.baseChange a.toRingHom = F'.disjointUnion G' hc := by
    have hh := namedFamily_productAtCentres_baseChange a.toRingHom (0 : Polynomial k) t lam mu
    simp only [map_zero] at hh
    exact hh.trans (namedFamily_productAtCentres_eq_disjointUnion A 0 b lam mu hb)
  have hNat := familyTriplePoint_natural (S := k) hlam hmu rnk F G H a
  rw [hF, hG, hH] at hNat
  let j := principalMap t
  let _ : IsSchemeTheoreticallyDominant j :=
    principalMap_isSchemeTheoreticallyDominant Polynomial.X_ne_zero
  exact exists_factor_globalUnionGraphClosure_of_dominant (S := k) hlam hmu rnk
    j (familyTriplePoint hlam hmu rnk F G H) q (hq.trans hNat)

private theorem card_eq_add_of_rowLen_eq_add (lam mu nu : YoungDiagram)
    (hrow : ∀ i, nu.rowLen i = lam.rowLen i + mu.rowLen i) :
    nu.card = lam.card + mu.card := by
  let H := max (lam.colLen 0) (mu.colLen 0)
  have hl : lam.colLen 0 ≤ H := le_max_left _ _
  have hm : mu.colLen 0 ≤ H := le_max_right _ _
  have hn : nu.colLen 0 ≤ H := by
    by_contra! hBad
    have hp : 0 < nu.rowLen H :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hBad)
    rw [hrow, YoungDiagram.rowLen_eq_zero_of_colLen_le hl,
      YoungDiagram.rowLen_eq_zero_of_colLen_le hm, Nat.add_zero] at hp
    exact (Nat.lt_irrefl 0) hp
  rw [YoungDiagram.card_eq_sum_range_rowLen nu hn, YoungDiagram.card_eq_sum_range_rowLen lam hl,
    YoungDiagram.card_eq_sum_range_rowLen mu hm]
  simp only [hrow, Finset.sum_add_distrib]

/-- The monomial point of a componentwise row sum is an actual point of the
global scheme-theoretic union graph. -/
theorem exists_monomial_rowSum_globalUnionGraphClosure (nu : YoungDiagram)
    (hrow : ∀ i, nu.rowLen i = lam.rowLen i + mu.rowLen i) :
    ∃ p : Spec (CommRingCat.of k) ⟶ globalUnionGraphClosure k hlam hmu rnk,
      p ≫ (globalUnionGraphMap k hlam hmu rnk).imageι =
        familyTriplePoint (S := k) hlam hmu rnk
          ((atCentre k 0 lam).namedFamily (length_atCentre k 0 lam))
          ((atCentre k 0 mu).namedFamily (length_atCentre k 0 mu))
          ((atCentre k 0 nu).namedFamily
            ((length_atCentre k 0 nu).trans (card_eq_add_of_rowLen_eq_add lam mu nu hrow))) := by
  obtain ⟨p, hp⟩ := exists_shifted_family_factor_globalUnionGraphClosure k lam mu hlam hmu
  let e : Polynomial k →ₐ[k] k := Polynomial.aeval 0
  refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ p, ?_⟩
  rw [Category.assoc, hp, ← familyTriplePoint_natural (S := k) _ _ _ _ _ _ e,
    namedFamily_atCentre_baseChange, namedFamily_atCentre_baseChange,
    namedFamily_productAtCentres_baseChange]
  have hx : e.toRingHom t = 0 := Polynomial.aeval_X 0
  simp only [map_zero, hx]
  rw [namedFamily_productAtCentres_same k 0 lam mu nu hrow (card_eq_add_of_rowLen_eq_add lam mu nu hrow)]

end QtSelection.Geometry.RowPolynomials
