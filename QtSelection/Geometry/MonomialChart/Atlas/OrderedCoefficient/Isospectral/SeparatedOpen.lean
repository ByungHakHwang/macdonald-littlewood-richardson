import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedBlocks

/-!
# The cross-block separated open of the space of ordered points

For each pair of labels in different blocks at least one of the two
coordinate differences must be nonzero in the associated residue field.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {n m : ℕ}

/-- The difference of one coordinate at two labels in distinct blocks. -/
def orderedCrossDifference (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) (b : Bool) :
    OrderedCoordinateRing S (n + m) :=
  MvPolynomial.X (⟨Fin.castAdd m i.down⟩, b) - MvPolynomial.X (⟨Fin.natAdd n j.down⟩, b)

/-- The open where each cross-block pair of labels denotes two distinct points. -/
def orderedBlocksSeparatedOpen (n m : ℕ) : (orderedPointSpace S (n + m)).Opens :=
  ⨅ ij : OrderedLabel.{u} n × OrderedLabel.{u} m,
    PrimeSpectrum.basicOpen (orderedCrossDifference S ij.1 ij.2 false) ⊔
      PrimeSpectrum.basicOpen (orderedCrossDifference S ij.1 ij.2 true)

theorem mem_orderedBlocksSeparatedOpen_iff (x : orderedPointSpace S (n + m)) :
    x ∈ orderedBlocksSeparatedOpen S n m ↔
      ∀ i : OrderedLabel.{u} n, ∀ j : OrderedLabel.{u} m,
        orderedCrossDifference S i j false ∉ x.asIdeal ∨
          orderedCrossDifference S i j true ∉ x.asIdeal := by
  change x ∈ ((orderedBlocksSeparatedOpen S n m : (orderedPointSpace S (n + m)).Opens) : Set _) ↔ _
  rw [orderedBlocksSeparatedOpen, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter, Prod.forall]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  let y : PrimeSpectrum (OrderedCoordinateRing S (n + m)) := x
  change y ∈ (PrimeSpectrum.basicOpen (orderedCrossDifference S i j false) ⊔
    PrimeSpectrum.basicOpen (orderedCrossDifference S i j true) :
      TopologicalSpace.Opens (PrimeSpectrum (OrderedCoordinateRing S (n + m)))) ↔ _
  rw [TopologicalSpace.Opens.mem_sup, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen]

variable {K : Type u} [Field K] [Algebra S K]

/-- Membership in the separated open tests the actual label pairs of a field-valued point. -/
theorem orderedPointOf_mem_orderedBlocksSeparatedOpen_iff
    (p : OrderedLabel.{u} n → K × K) (q : OrderedLabel.{u} m → K × K) :
    orderedPointOf S (orderedAppend p q) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈
        orderedBlocksSeparatedOpen S n m ↔ ∀ i j, p i ≠ q j := by
  rw [mem_orderedBlocksSeparatedOpen_iff]
  have hEval (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) (b : Bool) :
      orderedCrossDifference S i j b ∈
          (orderedPointOf S (orderedAppend p q) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)).asIdeal ↔
        (if b then (p i).2 = (q j).2 else (p i).1 = (q j).1) := by
    change orderedPointEval S (orderedAppend p q) (orderedCrossDifference S i j b) ∈
      (⊥ : Ideal K) ↔ _
    rw [Ideal.mem_bot, orderedCrossDifference, map_sub, sub_eq_zero]
    cases b <;> simp [orderedPointEval]
  simp only [hEval, Bool.false_eq_true, ↓reduceIte, ne_eq, Prod.ext_iff, not_and_or]

/-- Every field-valued point of the ordered affine space over the base is
evaluation on a list of coordinate pairs. -/
theorem exists_orderedPointOf_eq_of_over_base
    (z : Spec (CommRingCat.of K) ⟶ orderedPointSpace S n)
    (hz : z ≫ orderedPointToBase S n = Spec.map (CommRingCat.ofHom (algebraMap S K))) :
    ∃ p : OrderedLabel.{u} n → K × K, z = orderedPointOf S p := by
  let g := (Spec.preimage z).hom
  have hg : g.comp (algebraMap S (OrderedCoordinateRing S n)) = algebraMap S K := by
    rw [← Spec.map_preimage z, orderedPointToBase, ← Spec.map_comp, Spec.map_inj] at hz
    exact congrArg CommRingCat.Hom.hom hz
  let f : OrderedCoordinateRing S n →ₐ[S] K :=
    { __ := g, commutes' := fun s ↦ DFunLike.congr_fun hg s }
  let p : OrderedLabel.{u} n → K × K := fun i ↦ (f (MvPolynomial.X (i, false)), f (MvPolynomial.X (i, true)))
  have hp : orderedPointEval S p = f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    cases b <;> simp [orderedPointEval, p]
  refine ⟨p, ?_⟩
  unfold orderedPointOf
  rw [hp]
  exact (Spec.map_preimage z).symm

end QtSelection.Geometry.MonomialChart.Atlas
