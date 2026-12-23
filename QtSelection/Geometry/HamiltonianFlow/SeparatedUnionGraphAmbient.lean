import QtSelection.Geometry.HamiltonianFlow.SeparatedHilbertAffinePoints

/-!
# Merging two separated union-graph triples
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

/-- The three total lengths are the coordinatewise sums of the two graph length lists. -/
theorem unionGraphLengths_add (n m n' m' : ℕ) (i : Fin 3) :
    unionGraphLengths n m i + unionGraphLengths n' m' i =
      unionGraphLengths (n + n') (m + m') i := by
  fin_cases i
  · rfl
  · rfl
  · exact add_add_add_comm _ _ _ _

variable (S : Type u) [CommRing S] (n m n' m' : ℕ)

local notation "L" => unionGraphLengths n m
local notation "R" => unionGraphLengths n' m'
local notation "T" => unionGraphLengths (n + n') (m + m')
local notation "Z" => (separatedHilbertTriplesOpen S L R : Scheme)

/-- The coordinatewise added lengths are reindexed as the actual graph lengths. -/
def mergeLengthCast :
    tripleProduct (hilbertFactors S (fun i ↦ L i + R i)) ⟶
      hilbertTriple S (n + n') (m + m') ((n + n') + (m + m')) :=
  tripleMap _ (hilbertFactors S T)
    (fun i ↦ eqToHom (congrArg (hilbertScheme S) (unionGraphLengths_add n m n' m' i)))
    (fun i ↦ hilbertToBase_cast S (unionGraphLengths_add n m n' m' i))

/-- The union of separated triples maps to the actual total graph ambient. -/
def separatedUnionGraphAmbient :
    Z ⟶ hilbertTriple S (n + n') (m + m') ((n + n') + (m + m')) :=
  separatedHilbertUnion S L R ≫ mergeLengthCast S n m n' m'

/-- The map from the separated open to the total graph ambient is étale. -/
theorem etale_separatedUnionGraphAmbient [IsNoetherianRing S] :
    Etale (separatedUnionGraphAmbient S n m n' m') := by
  let : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun f g hf hg ↦ by
      let : Etale f := hf
      let : Etale g := hg
      exact Etale.etale_comp f g⟩
  let : Etale (mergeLengthCast S n m n' m') :=
    tripleMap_mem_of_stable @Etale _ _ _ _ (fun _ ↦ inferInstance)
  let : Etale (separatedHilbertUnion S L R) :=
    etale_separatedHilbertUnion S _ _
  unfold separatedUnionGraphAmbient
  infer_instance

variable {A : Type u} [CommRing A] [Algebra S A]

/-- A triple of affine families indexed by the roles of a union graph. -/
def unionGraphFamilies {n m : ℕ}
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (H : AffineFamily PlaneVar A (n + m)) :
    ∀ i, AffineFamily PlaneVar A (unionGraphLengths n m i) :=
  Fin.cases F (Fin.cases G (fun _ ↦ H))

@[reassoc]
theorem hilbertFamilyTriple_comp_projection {n m : ℕ}
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (H : AffineFamily PlaneVar A (n + m)) (i : Fin 3) :
    hilbertFamilyTriple S F G H ≫ tripleProjection (hilbertFactors S (unionGraphLengths n m)) i =
      familyToHilbert S (unionGraphFamilies F G H i) := by
  fin_cases i
  · exact (hilbertFamilyTriple_fst_assoc S F G H
      (pullback.fst (hilbertToBase S n) (hilbertToBase S m))).trans (hilbertFamilyPair_fst S F G)
  · exact (hilbertFamilyTriple_fst_assoc S F G H
      (pullback.snd (hilbertToBase S n) (hilbertToBase S m))).trans (hilbertFamilyPair_snd S F G)
  · exact hilbertFamilyTriple_snd S F G H

end QtSelection.Geometry.MonomialChart.Atlas
