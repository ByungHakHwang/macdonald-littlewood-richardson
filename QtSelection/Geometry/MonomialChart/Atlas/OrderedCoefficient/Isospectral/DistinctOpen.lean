import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedSplit
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedOpen

/-!
# The open of distinct ordered points

Every unequal pair of labels has a coordinate difference that is nonzero in
the residue field. This condition implies the separation of the two blocks
and persists on selecting the second block.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S]

/-- The difference of the indicated coordinate at two labels. -/
def orderedCoordinateDifference {n : ℕ} (i j : OrderedLabel.{u} n) (b : Bool) :
    OrderedCoordinateRing S n :=
  MvPolynomial.X (i, b) - MvPolynomial.X (j, b)

/-- The open of ordered configurations of pairwise distinct plane points. -/
def orderedDistinctOpen (n : ℕ) : (orderedPointSpace S n).Opens :=
  ⨅ ij : { ij : OrderedLabel.{u} n × OrderedLabel.{u} n // ij.1 ≠ ij.2 },
    PrimeSpectrum.basicOpen (orderedCoordinateDifference S ij.1.1 ij.1.2 false) ⊔
      PrimeSpectrum.basicOpen (orderedCoordinateDifference S ij.1.1 ij.1.2 true)

theorem mem_orderedDistinctOpen_iff {n : ℕ} (x : orderedPointSpace S n) :
    x ∈ orderedDistinctOpen S n ↔
      ∀ i j : OrderedLabel.{u} n, i ≠ j →
        orderedCoordinateDifference S i j false ∉ x.asIdeal ∨
          orderedCoordinateDifference S i j true ∉ x.asIdeal := by
  change x ∈ (orderedDistinctOpen S n : Set (orderedPointSpace S n)) ↔ _
  rw [orderedDistinctOpen, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  simp only [Subtype.forall, Prod.forall]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  let y : PrimeSpectrum (OrderedCoordinateRing S n) := x
  change y ∈ (PrimeSpectrum.basicOpen (orderedCoordinateDifference S i j false) ⊔
    PrimeSpectrum.basicOpen (orderedCoordinateDifference S i j true) :
    TopologicalSpace.Opens (PrimeSpectrum (OrderedCoordinateRing S n))) ↔ _
  rw [TopologicalSpace.Opens.mem_sup, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen]

/-- With at most one label there is no pair of labels to separate. -/
theorem orderedDistinctOpen_eq_top_of_subsingleton (n : ℕ) [Subsingleton (OrderedLabel.{u} n)] :
    orderedDistinctOpen S n = ⊤ := by
  apply top_unique
  intro x _
  exact (mem_orderedDistinctOpen_iff S x).mpr fun i j h ↦ (h (Subsingleton.elim i j)).elim

@[simp]
theorem orderedDistinctOpen_one : orderedDistinctOpen S 1 = ⊤ :=
  orderedDistinctOpen_eq_top_of_subsingleton S 1

@[simp]
theorem orderedDistinctOpen_zero : orderedDistinctOpen S 0 = ⊤ :=
  orderedDistinctOpen_eq_top_of_subsingleton S 0

/-- Pairwise distinct labels in particular separate the two blocks. -/
theorem orderedDistinctOpen_le_orderedBlocksSeparatedOpen (n m : ℕ) :
    orderedDistinctOpen S (n + m) ≤ orderedBlocksSeparatedOpen S n m := by
  intro x hx
  apply (mem_orderedBlocksSeparatedOpen_iff S x).mpr
  intro i j
  refine (mem_orderedDistinctOpen_iff S x).mp hx ⟨Fin.castAdd m i.down⟩ ⟨Fin.natAdd n j.down⟩ ?_
  intro h
  have hv := congrArg (fun k : OrderedLabel.{u} (n + m) ↦ k.down.val) h
  change i.down.val = n + j.down.val at hv
  omega

private theorem orderedCoordinateDifference_mem_secondBlock_iff {n m : ℕ}
    (x : orderedPointSpace S (n + m)) (i j : OrderedLabel.{u} m) (b : Bool) :
    orderedCoordinateDifference S i j b ∈ (orderedSecondBlockMap S n m x).asIdeal ↔
      orderedCoordinateDifference S ⟨Fin.natAdd n i.down⟩ ⟨Fin.natAdd n j.down⟩ b ∈ x.asIdeal := by
  let f : OrderedCoordinateRing S m →ₐ[S] OrderedCoordinateRing S (n + m) := MvPolynomial.rename (R := S)
    (fun k : OrderedLabel.{u} m × Bool ↦ (⟨Fin.natAdd n k.1.down⟩, k.2))
  change f (orderedCoordinateDifference S i j b) ∈ x.asIdeal ↔ _
  simp only [f, orderedCoordinateDifference, map_sub, MvPolynomial.rename_X]

/-- The second block of a pairwise distinct configuration is pairwise distinct. -/
theorem orderedDistinctOpen_le_preimage_orderedSecondBlockMap (n m : ℕ) :
    orderedDistinctOpen S (n + m) ≤ (orderedSecondBlockMap S n m) ⁻¹ᵁ orderedDistinctOpen S m := by
  intro x hx
  change orderedSecondBlockMap S n m x ∈ orderedDistinctOpen S m
  apply (mem_orderedDistinctOpen_iff S _).mpr
  intro i j hij
  simp only [orderedCoordinateDifference_mem_secondBlock_iff S (n := n) (m := m) x i j false,
    orderedCoordinateDifference_mem_secondBlock_iff S (n := n) (m := m) x i j true]
  apply (mem_orderedDistinctOpen_iff S x).mp hx
  intro h
  apply hij
  apply ULift.ext
  exact Fin.natAdd_injective m n (congrArg ULift.down h)

/-- For field-valued configurations the open tests injectivity of the labels. -/
theorem orderedPointOf_mem_orderedDistinctOpen_iff {n : ℕ} {K : Type u} [Field K] [Algebra S K]
    (p : OrderedLabel.{u} n → K × K) :
    orderedPointOf S p (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈ orderedDistinctOpen S n ↔
      Function.Injective p := by
  rw [mem_orderedDistinctOpen_iff]
  have hEval (i j : OrderedLabel.{u} n) (b : Bool) : orderedCoordinateDifference S i j b ∈
      (orderedPointOf S p (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)).asIdeal ↔
        (if b then (p i).2 = (p j).2 else (p i).1 = (p j).1) := by
    change orderedPointEval S p (orderedCoordinateDifference S i j b) ∈ (⊥ : Ideal K) ↔ _
    rw [Ideal.mem_bot, orderedCoordinateDifference, map_sub, sub_eq_zero]
    cases b <;> simp [orderedPointEval]
  simp only [hEval, Bool.false_eq_true, ↓reduceIte, ← not_and_or, ← Prod.ext_iff]
  exact ⟨fun h i j hij ↦ not_imp_not.mp (h i j) hij, fun h i j ↦ mt (h (a₁ := i) (a₂ := j))⟩

end QtSelection.Geometry.MonomialChart.Atlas
