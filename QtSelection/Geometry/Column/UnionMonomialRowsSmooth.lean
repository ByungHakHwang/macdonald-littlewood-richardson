import QtSelection.Geometry.Character.RowHaiman
import QtSelection.Geometry.Column.UnionMonomialColumnsSmooth
import QtSelection.Geometry.Column.UnionMonomialTranspose

/-!
# Smoothness and support for row and column monomial triples
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas Replication
open QuadraticChart (PlaneVar)

universe u

/-- A diagram whose cells all lie in the first column is determined by its cardinality. -/
theorem eq_curvilinearColumnDiagram_of_cells (μ : YoungDiagram)
    (h : ∀ c ∈ μ, c.2 = 0) : μ = curvilinearColumnDiagram μ.card := by
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le
  · rintro ⟨i, j⟩ hc
    change (i, j) ∈ μ at hc
    have hj : j = 0 := h (i, j) hc
    subst j
    change (i, 0) ∈ curvilinearColumnDiagram μ.card
    have hsub : (curvilinearColumnDiagram (i + 1)).cells ⊆ μ.cells := by
      rintro ⟨k, l⟩ hl
      change (k, l) ∈ curvilinearColumnDiagram (i + 1) at hl
      obtain ⟨hk, rfl⟩ := mem_curvilinearColumnDiagram.mp hl
      exact μ.up_left_mem (Nat.le_of_lt_succ hk) le_rfl hc
    have hcard := Finset.card_le_card hsub
    change (curvilinearColumnDiagram (i + 1)).card ≤ μ.card at hcard
    rw [curvilinearColumnDiagram_card] at hcard
    exact mem_curvilinearColumnDiagram.mpr ⟨hcard, rfl⟩
  · change (curvilinearColumnDiagram μ.card).card ≤ μ.card
    rw [curvilinearColumnDiagram_card]

/-- A diagram whose cells all lie in the first row is determined by its cardinality. -/
theorem eq_curvilinearRowDiagram_of_cells (μ : YoungDiagram)
    (h : ∀ c ∈ μ, c.1 = 0) : μ = curvilinearRowDiagram μ.card := by
  have hc : ∀ c ∈ μ.transpose, c.2 = 0 := fun c hc ↦ h c.swap (YoungDiagram.mem_transpose.mp hc)
  have he := congrArg YoungDiagram.transpose (eq_curvilinearColumnDiagram_of_cells μ.transpose hc)
  rwa [YoungDiagram.transpose_transpose, YoungDiagram.card_transpose] at he

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum

private def axisDiagrams (shape : ℕ → YoungDiagram) (n m : ℕ) : Role → YoungDiagram
  | .left => shape n
  | .right => shape m
  | .output => shape (n + m)

private theorem axisDiagrams_sizes (shape : ℕ → YoungDiagram) (h : ∀ k, (shape k).card = k) :
    GraphDiagramSizes (axisDiagrams shape n m) n m := ⟨h n, h m, h (n + m)⟩

omit [Algebra ℚ K] in
private theorem familyTriplePoint_eq_familyTripleToFerrers
    (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m)
    (H : AffineFamily PlaneVar K (n + m)) :
    familyTriplePoint (S := K) hn hm hsum F G H = familyTripleToFerrers (S := K) hn hm F G H := by
  apply pullback.hom_ext
  · rw [familyTriplePoint_fst, familyTripleToFerrers_fst]
    apply pullback.hom_ext
    · rw [familyInputPair_fst, familyPairToFerrers_fst]
    · rw [familyInputPair_snd, familyPairToFerrers_snd]
  · rw [familyTriplePoint_snd, familyTripleToFerrers_snd]

private theorem exists_smooth_columns :
    ∃ p : Spec (CommRingCat.of K) ⟶ Γ,
      p ≫ j = globalGraphMonomialPoint K (axisDiagrams curvilinearColumnDiagram n m) hn hm
        (axisDiagrams_sizes _ curvilinearColumnDiagram_card) ∧
      p (⊥ : PrimeSpectrum K) ∈ (π).smoothLocus := by
  obtain ⟨p, hp, hs⟩ := exists_smooth_monomialColumns_globalUnionGraphClosure K hn hm hsum
  refine ⟨p, hp.trans ?_, hs⟩
  rw [familyTriplePoint_eq_familyTripleToFerrers]
  rfl

private theorem exists_smooth_rows :
    ∃ p : Spec (CommRingCat.of K) ⟶ Γ,
      p ≫ j = globalGraphMonomialPoint K (axisDiagrams curvilinearRowDiagram n m) hn hm
        (axisDiagrams_sizes _ curvilinearRowDiagram_card) ∧
      p (⊥ : PrimeSpectrum K) ∈ (π).smoothLocus := by
  obtain ⟨p, hp, hs⟩ := exists_smooth_columns K hn hm
  let D := axisDiagrams curvilinearColumnDiagram n m
  have hD : (fun i ↦ (D i).transpose) = axisDiagrams curvilinearRowDiagram n m := by
    funext i
    cases i <;> rfl
  have hr := globalGraphMonomialPoint_axisExchange_smooth K D hn hm
    (axisDiagrams_sizes _ curvilinearColumnDiagram_card) p hp (⊥ : PrimeSpectrum K) hs
  refine ⟨p ≫ coordinateChangeUnionClosure hn hm (planeAxisExchange K), ?_, hr.2⟩
  exact hr.1.trans (globalGraphMonomialPoint_eq_of_diagrams K _ hn hm _ _ hD)

/-- The standard all-row monomial triple is a smooth point of the actual graph closure. -/
theorem exists_smooth_monomialRows_globalUnionGraphClosure (h : 0 < n + m) :
    ∃ p : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm h,
      p ≫ (globalUnionGraphMap K hn hm h).imageι =
        familyTriplePoint (S := K) hn hm h
          (curvilinearRowDiagram_card n ▸ namedDiagramAffineFamily K (curvilinearRowDiagram n))
          (curvilinearRowDiagram_card m ▸ namedDiagramAffineFamily K (curvilinearRowDiagram m))
          (curvilinearRowDiagram_card (n + m) ▸
            namedDiagramAffineFamily K (curvilinearRowDiagram (n + m))) ∧
      p (⊥ : PrimeSpectrum K) ∈ (globalUnionGraphClosureToBase K hn hm h).smoothLocus := by
  obtain ⟨p, hp, hs⟩ := exists_smooth_rows K hn hm
  refine ⟨p, hp.trans ?_, hs⟩
  rw [familyTriplePoint_eq_familyTripleToFerrers]
  rfl

/-- Every monomial triple of matching sizes supported on a common coordinate
axis gives a smooth point of the actual graph closure. -/
theorem exists_smooth_monomialAxis_globalUnionGraphClosure (D : Role → YoungDiagram)
    (h : GraphDiagramSizes D n m)
    (ha : (∀ i c, c ∈ D i → c.2 = 0) ∨ (∀ i c, c ∈ D i → c.1 = 0)) :
    ∃ p : Spec (CommRingCat.of K) ⟶ Γ,
      p ≫ j = globalGraphMonomialPoint K D hn hm h ∧ p (⊥ : PrimeSpectrum K) ∈ (π).smoothLocus := by
  rcases ha with hc | hr
  · have hD : D = axisDiagrams curvilinearColumnDiagram n m := by
      funext i
      have e := eq_curvilinearColumnDiagram_of_cells (D i) (hc i)
      cases i
      · simpa only [h.1, axisDiagrams] using e
      · simpa only [h.2.1, axisDiagrams] using e
      · simpa only [h.2.2, axisDiagrams] using e
    subst D
    exact exists_smooth_columns K hn hm
  · have hD : D = axisDiagrams curvilinearRowDiagram n m := by
      funext i
      have e := eq_curvilinearRowDiagram_of_cells (D i) (hr i)
      cases i
      · simpa only [h.1, axisDiagrams] using e
      · simpa only [h.2.1, axisDiagrams] using e
      · simpa only [h.2.2, axisDiagrams] using e
    subst D
    exact exists_smooth_rows K hn hm

/-- Common-axis diagrams of matching sizes lie on the scheme-theoretic union graph. -/
theorem exists_monomialAxis_globalUnionGraphClosure (D : Role → YoungDiagram)
    (h : GraphDiagramSizes D n m)
    (ha : (∀ i c, c ∈ D i → c.2 = 0) ∨ (∀ i c, c ∈ D i → c.1 = 0)) :
    ∃ p : Spec (CommRingCat.of K) ⟶ Γ, p ≫ j = globalGraphMonomialPoint K D hn hm h := by
  obtain ⟨p, hp, _⟩ := exists_smooth_monomialAxis_globalUnionGraphClosure K hn hm D h ha
  exact ⟨p, hp⟩

end QtSelection.Geometry.Column
