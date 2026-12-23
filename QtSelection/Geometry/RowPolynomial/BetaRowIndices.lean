import QtSelection.Geometry.RowPolynomial.TangentDivisibility
import QtSelection.LR.Horn.IndexSets
import PartitionDivision.TauCeti.Combinatorics.Young.BetaNumbers

/-!
# Beta numbers of selected rows

The beta numbers of the diagram attached to a Horn index set are its
selected row indices in decreasing order. The bounded beta numbers also
distinguish the Schur shapes in the alternating row calculation.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomial

open QtSelection.LR.Horn

/-- The beta number attached to a row of `pi I` is the corresponding
position of the chosen index set, read in decreasing order. -/
theorem betaNumber_pi {g : ℕ} (I : Finset (Fin g)) (i : Fin I.card) :
    (pi I).betaNumber I.card i = (position I i.rev).val := by
  rw [YoungDiagram.betaNumber_def, rowLen_pi]
  have h := card_compl_filter_lt_position_add I i.rev
  rw [Fin.val_rev] at h ⊢
  omega

/-- A distinct bounded diagram lacks at least one beta number of the
first diagram. -/
theorem exists_betaNumber_missing_of_ne {s : ℕ} (μ ν : YoungDiagram)
    (hμ : μ.colLen 0 ≤ s) (hν : ν.colLen 0 ≤ s) (hne : μ ≠ ν) :
    ∃ i : Fin s, ∀ j : Fin s, μ.betaNumber s i ≠ ν.betaNumber s j := by
  by_contra! h
  choose f hf using h
  have hfInj : Function.Injective f := by
    intro i j hij
    apply (μ.strictAnti_betaNumber s).injective
    exact (hf i).trans (hij ▸ (hf j).symm)
  have hfun :
      (fun i : Fin s ↦ μ.betaNumber s i) = (fun j : Fin s ↦ ν.betaNumber s j) ∘ f :=
    funext hf
  have hrange :
      Set.range (fun i : Fin s ↦ μ.betaNumber s i) =
        Set.range (fun j : Fin s ↦ ν.betaNumber s j) := by
    rw [hfun, (Finite.surjective_of_injective hfInj).range_comp]
  have hbeta := ((μ.strictAnti_betaNumber s).range_inj_of_wellFoundedGT
    (ν.strictAnti_betaNumber s)).mp hrange
  exact hne (YoungDiagram.eq_of_betaNumber_eq hμ hν (fun i hi ↦ congrFun hbeta ⟨i, hi⟩))

end QtSelection.Geometry.RowPolynomial

namespace QtSelection.Geometry.RowPolynomials

open QtSelection.LR.Horn RowPolynomial

/-- The row polynomials at the beta-number indices of a Horn shape multiply
to the product over the original Horn index set. -/
theorem prod_polynomial_betaNumber_pi_eq_rowProduct {R : Type*} [CommRing R]
    {height g : ℕ} (rows : RowPolynomials R height) (I : Finset (Fin g)) :
    (∏ i : Fin I.card, rows.polynomial ((pi I).betaNumber I.card i)) =
      rows.rowProduct (I.map Fin.valEmbedding) := by
  simp only [betaNumber_pi]
  have hpos : Finset.univ.map (position I).toEmbedding = I :=
    Finset.map_orderEmbOfFin_univ I rfl
  calc
    _ = ∏ i : Fin I.card, rows.polynomial (position I i).val :=
      Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
    _ = ∏ j ∈ Finset.univ.map (position I).toEmbedding, rows.polynomial j.val :=
      (Finset.prod_map (Finset.univ : Finset (Fin I.card)) (position I).toEmbedding
        (fun j : Fin g ↦ rows.polynomial j.val)).symm
    _ = _ := by rw [hpos, rowProduct, Finset.prod_map]; rfl

end QtSelection.Geometry.RowPolynomials
