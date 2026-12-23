import QtSelection.Geometry.HamiltonianFlow.SeparatedHilbertTriples

/-!
# Affine points of the separated Hilbert-triples open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] {L R : Fin 3 → ℕ}
variable {A : Type u} [CommRing A] [Algebra S A]
variable (F : ∀ i, AffineFamily PlaneVar A (L i)) (G : ∀ i, AffineFamily PlaneVar A (R i))

/-- The projected families at a point of the separation open are coprime
across the two blocks. -/
theorem separatedHilbert_coprime_of_projections
    (x : Spec (CommRingCat.of A) ⟶ (separatedHilbertTriplesOpen S L R : Scheme))
    (hF : ∀ i, x ≫ separatedHilbertToTwoTriples S L R ≫ pullback.fst _ _ ≫
      tripleProjection (hilbertFactors S L) i = familyToHilbert S (F i))
    (hG : ∀ i, x ≫ separatedHilbertToTwoTriples S L R ≫ pullback.snd _ _ ≫
      tripleProjection (hilbertFactors S R) i = familyToHilbert S (G i))
    (i j : Fin 3) : IsCoprime (F i).ideal (G j).ideal := by
  have hPair : x ≫ separatedHilbertToTwoTriples S L R ≫ crossHilbertPair S L R i j =
      hilbertFamilyPair S (F i) (G j) := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, crossHilbertPair_fst, hilbertFamilyPair_fst] using hF i
    · simpa only [Category.assoc, crossHilbertPair_snd, hilbertFamilyPair_snd] using hG j
  apply (AffineFamily.isCoprime_iff_forall_mem_disjointLocus (F i) (G j)).mpr
  intro p
  let q : Spec (CommRingCat.of A) := p
  change q ∈ (F i).disjointOpen (G j)
  rw [← hilbertFamilyPair_preimage_disjoint S (F i) (G j), ← hPair]
  exact hilbertTriplesSeparationOpen_le S L R i j (x q).property

/-- Coordinatewise union on separated affine points represents the union
of each pair of projected families. -/
theorem separatedHilbertUnion_on_affine
    (x : Spec (CommRingCat.of A) ⟶ (separatedHilbertTriplesOpen S L R : Scheme)) (i : Fin 3)
    (hF : x ≫ separatedHilbertToTwoTriples S L R ≫ pullback.fst _ _ ≫
      tripleProjection (hilbertFactors S L) i = familyToHilbert S (F i))
    (hG : x ≫ separatedHilbertToTwoTriples S L R ≫ pullback.snd _ _ ≫
      tripleProjection (hilbertFactors S R) i = familyToHilbert S (G i))
    (hc : IsCoprime (F i).ideal (G i).ideal) :
    x ≫ separatedHilbertUnion S L R ≫
        tripleProjection (hilbertFactors S (fun j ↦ L j + R j)) i =
      familyToHilbert S ((F i).disjointUnion (G i) hc) := by
  have hPair : x ≫ separatedHilbertPair S L R i = hilbertFamilyDisjointPair S (F i) (G i) hc := by
    rw [← cancel_mono (hilbertDisjointPairOpen S (L i) (R i)).ι,
      hilbertFamilyDisjointPair_comp_ι]
    apply pullback.hom_ext
    · simp only [Category.assoc, hilbertFamilyPair_fst]
      exact (congrArg (x ≫ ·) (separatedHilbertToTwoTriples_fst S L R i).symm).trans hF
    · simp only [Category.assoc, hilbertFamilyPair_snd]
      exact (congrArg (x ≫ ·) (separatedHilbertToTwoTriples_snd S L R i).symm).trans hG
  rw [separatedHilbertUnion_projection, ← Category.assoc, hPair, hilbertFamilyDisjointPair_union]

/-- Six affine families with cross-block coprime ideals give a point of
the separated Hilbert-triples open. -/
theorem exists_separatedHilbert_point
    (hc : ∀ i j, IsCoprime (F i).ideal (G j).ideal) :
    ∃ x : Spec (CommRingCat.of A) ⟶ (separatedHilbertTriplesOpen S L R : Scheme),
      (∀ i, x ≫ separatedHilbertToTwoTriples S L R ≫ pullback.fst _ _ ≫
        tripleProjection (hilbertFactors S L) i = familyToHilbert S (F i)) ∧
      (∀ i, x ≫ separatedHilbertToTwoTriples S L R ≫ pullback.snd _ _ ≫
        tripleProjection (hilbertFactors S R) i = familyToHilbert S (G i)) := by
  let z := tripleLift (diagonalDisjointBases S L R) (Spec.algebraMap S A)
    (fun i ↦ hilbertFamilyDisjointPair S (F i) (G i) (hc i i)) (fun i ↦ by
      simp only [hilbertFamilyDisjointPair_comp_ι_assoc, hilbertFamilyPair_fst_assoc,
        familyToHilbert_over_base])
  have hMaps (i j : Fin 3) : z ≫ diagonalDisjointToTwoTriples S L R ≫ crossHilbertPair S L R i j =
      hilbertFamilyPair S (F i) (G j) := by
    apply pullback.hom_ext <;> simp [z, diagonalDisjointToTwoTriples, Category.assoc]
  have hRange : Set.range z ⊆ Set.range (separatedHilbertTriplesOpen S L R).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    change diagonalDisjointToTwoTriples S L R (z p) ∈
      (hilbertTriplesSeparationOpen S L R : Set (twoHilbertTriples S L R))
    rw [hilbertTriplesSeparationOpen, TopologicalSpace.Opens.coe_finset_inf, Finset.inf_eq_iInf]
    simp only [Set.iInf_eq_iInter, Set.mem_iInter, Finset.mem_univ, forall_const]
    rintro ⟨i, j⟩
    change p ∈ (z ≫ diagonalDisjointToTwoTriples S L R ≫ crossHilbertPair S L R i j) ⁻¹ᵁ
      hilbertDisjointPairOpen S (L i) (R j)
    rw [hMaps, hilbertFamilyPair_preimage_disjoint]
    exact (AffineFamily.isCoprime_iff_forall_mem_disjointLocus (F i) (G j)).mp (hc i j) p
  let x := IsOpenImmersion.lift (separatedHilbertTriplesOpen S L R).ι z hRange
  have hx : x ≫ (separatedHilbertTriplesOpen S L R).ι = z := IsOpenImmersion.lift_fac _ _ _
  refine ⟨x, ?_, ?_⟩
  · intro i
    change x ≫ (separatedHilbertTriplesOpen S L R).ι ≫ diagonalDisjointToTwoTriples S L R ≫
      pullback.fst _ _ ≫ tripleProjection (hilbertFactors S L) i = _
    rw [← Category.assoc x, hx]
    simp [z, diagonalDisjointToTwoTriples, Category.assoc]
  · intro i
    change x ≫ (separatedHilbertTriplesOpen S L R).ι ≫ diagonalDisjointToTwoTriples S L R ≫
      pullback.snd _ _ ≫ tripleProjection (hilbertFactors S R) i = _
    rw [← Category.assoc x, hx]
    simp [z, diagonalDisjointToTwoTriples, Category.assoc]

end QtSelection.Geometry.MonomialChart.Atlas
