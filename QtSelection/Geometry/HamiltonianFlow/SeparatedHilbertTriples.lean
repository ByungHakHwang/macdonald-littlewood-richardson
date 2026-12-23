import QtSelection.Geometry.HamiltonianFlow.HilbertUnionGraph

/-!
# Two separated triples of plane Hilbert schemes

The separation open requires each member of the first triple to have
support disjoint from every member of the second triple. Coordinatewise
union on this open gives an étale map to the triple with added lengths.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (L R : Fin 3 → ℕ)

/-- The three Hilbert structure maps for a prescribed list of lengths. -/
abbrev hilbertFactors (i : Fin 3) := hilbertToBase S (L i)

/-- The product of two Hilbert triples over the coefficient base. -/
abbrev twoHilbertTriples : Scheme.{u} :=
  pullback (tripleProductToBase (hilbertFactors S L)) (tripleProductToBase (hilbertFactors S R))

/-- Project the two triples onto a choice of one factor from each triple. -/
def crossHilbertPair (i j : Fin 3) :
    twoHilbertTriples S L R ⟶ hilbertInputPair S (L i) (R j) :=
  pullback.lift (pullback.fst _ _ ≫ tripleProjection (hilbertFactors S L) i)
    (pullback.snd _ _ ≫ tripleProjection (hilbertFactors S R) j) (by
      rw [Category.assoc, Category.assoc, tripleProjection_toBase, tripleProjection_toBase]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem crossHilbertPair_fst (i j : Fin 3) :
    crossHilbertPair S L R i j ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ tripleProjection (hilbertFactors S L) i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem crossHilbertPair_snd (i j : Fin 3) :
    crossHilbertPair S L R i j ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ tripleProjection (hilbertFactors S R) j :=
  pullback.lift_snd _ _ _

private def crossDisjointOpen (ij : Fin 3 × Fin 3) : (twoHilbertTriples S L R).Opens :=
  crossHilbertPair S L R ij.1 ij.2 ⁻¹ᵁ hilbertDisjointPairOpen S (L ij.1) (R ij.2)

/-- The open where the two triples have mutually separated support. -/
def hilbertTriplesSeparationOpen : (twoHilbertTriples S L R).Opens :=
  Finset.univ.inf (crossDisjointOpen S L R)

theorem hilbertTriplesSeparationOpen_le (i j : Fin 3) :
    hilbertTriplesSeparationOpen S L R ≤
      crossHilbertPair S L R i j ⁻¹ᵁ hilbertDisjointPairOpen S (L i) (R j) := by
  change Finset.univ.inf (crossDisjointOpen S L R) ≤ crossDisjointOpen S L R (i, j)
  exact Finset.inf_le (f := crossDisjointOpen S L R) (Finset.mem_univ _)

/-- The three factors for coordinatewise disjoint union. -/
abbrev diagonalDisjointBases (i : Fin 3) :
    (hilbertDisjointPairOpen S (L i) (R i) : Scheme) ⟶ Spec (CommRingCat.of S) :=
  (hilbertDisjointPairOpen S (L i) (R i)).ι ≫
    pairedProductToBase (hilbertFactors S L) (hilbertFactors S R) i

/-- Forgetting diagonal disjointness identifies its locus with an open in
the product of the two triples. -/
def diagonalDisjointToTwoTriples :
    tripleProduct (diagonalDisjointBases S L R) ⟶ twoHilbertTriples S L R :=
  tripleMap (diagonalDisjointBases S L R)
    (pairedProductToBase (hilbertFactors S L) (hilbertFactors S R))
    (fun i ↦ (hilbertDisjointPairOpen S (L i) (R i)).ι) (fun _ ↦ rfl) ≫
      (regroupTripleProducts (hilbertFactors S L) (hilbertFactors S R)).inv

instance diagonalDisjointToTwoTriples_isOpenImmersion :
    IsOpenImmersion (diagonalDisjointToTwoTriples S L R) := by
  have h : IsOpenImmersion
      (tripleMap (diagonalDisjointBases S L R)
        (pairedProductToBase (hilbertFactors S L) (hilbertFactors S R))
        (fun i ↦ (hilbertDisjointPairOpen S (L i) (R i)).ι) (fun _ ↦ rfl)) :=
    tripleMap_mem_of_stable @IsOpenImmersion _ _ _ _ (fun _ ↦ inferInstance)
  unfold diagonalDisjointToTwoTriples
  infer_instance

/-- The separation open in the product of the three disjoint-pair schemes. -/
def separatedHilbertTriplesOpen :
    (tripleProduct (diagonalDisjointBases S L R)).Opens :=
  diagonalDisjointToTwoTriples S L R ⁻¹ᵁ hilbertTriplesSeparationOpen S L R

/-- The open immersion from separated data into the product of the triples. -/
abbrev separatedHilbertToTwoTriples :
    (separatedHilbertTriplesOpen S L R : Scheme) ⟶ twoHilbertTriples S L R :=
  (separatedHilbertTriplesOpen S L R).ι ≫ diagonalDisjointToTwoTriples S L R

/-- On each role, separated data select a disjoint pair. -/
abbrev separatedHilbertPair (i : Fin 3) :
    (separatedHilbertTriplesOpen S L R : Scheme) ⟶
      (hilbertDisjointPairOpen S (L i) (R i) : Scheme) :=
  (separatedHilbertTriplesOpen S L R).ι ≫ tripleProjection (diagonalDisjointBases S L R) i

@[reassoc]
theorem separatedHilbertToTwoTriples_fst (i : Fin 3) :
    separatedHilbertToTwoTriples S L R ≫ pullback.fst _ _ ≫ tripleProjection (hilbertFactors S L) i =
      separatedHilbertPair S L R i ≫ (hilbertDisjointPairOpen S (L i) (R i)).ι ≫ pullback.fst _ _ := by
  simp [diagonalDisjointToTwoTriples, Category.assoc]

@[reassoc]
theorem separatedHilbertToTwoTriples_snd (i : Fin 3) :
    separatedHilbertToTwoTriples S L R ≫ pullback.snd _ _ ≫ tripleProjection (hilbertFactors S R) i =
      separatedHilbertPair S L R i ≫ (hilbertDisjointPairOpen S (L i) (R i)).ι ≫ pullback.snd _ _ := by
  simp [diagonalDisjointToTwoTriples, Category.assoc]

/-- Form the coordinatewise union of two separated Hilbert triples. -/
def separatedHilbertUnion :
    (separatedHilbertTriplesOpen S L R : Scheme) ⟶
      tripleProduct (hilbertFactors S (fun i ↦ L i + R i)) :=
  (separatedHilbertTriplesOpen S L R).ι ≫ tripleMap (diagonalDisjointBases S L R)
    (hilbertFactors S (fun i ↦ L i + R i)) (fun i ↦ hilbertDisjointUnion S (L i) (R i))
    (fun i ↦ hilbertDisjointUnion_over_base S (L i) (R i))

@[reassoc]
theorem separatedHilbertUnion_projection (i : Fin 3) :
    separatedHilbertUnion S L R ≫ tripleProjection (hilbertFactors S (fun i ↦ L i + R i)) i =
      separatedHilbertPair S L R i ≫ hilbertDisjointUnion S (L i) (R i) := by
  simp [separatedHilbertUnion, Category.assoc]

/-- The actual coordinatewise disjoint-union morphism on separated
Hilbert triples is étale. -/
theorem etale_separatedHilbertUnion [IsNoetherianRing S] :
    Etale (separatedHilbertUnion S L R) := by
  let : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun f g hf hg ↦ by
      let : Etale f := hf
      let : Etale g := hg
      exact Etale.etale_comp f g⟩
  have h : Etale (tripleMap (diagonalDisjointBases S L R)
      (hilbertFactors S (fun i ↦ L i + R i)) (fun i ↦ hilbertDisjointUnion S (L i) (R i))
      (fun i ↦ hilbertDisjointUnion_over_base S (L i) (R i))) :=
    tripleMap_mem_of_stable @Etale _ _ _ _ (fun i ↦ etale_hilbertDisjointUnion S (L i) (R i))
  unfold separatedHilbertUnion
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
