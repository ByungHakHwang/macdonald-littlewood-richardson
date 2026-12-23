import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphAmbient
import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionIdeals

/-!
# The separated union-graph condition on affine test schemes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

private theorem twoBlockCondition {B : Type*} [CommRing B]
    (I J H I' J' H' : Ideal B)
    (hIJ' : IsCoprime I J') (hI'J : IsCoprime I' J)
    (hIH' : IsCoprime I H') (hI'H : IsCoprime I' H)
    (hJH' : IsCoprime J H') (hJ'H : IsCoprime J' H) :
    (IsCoprime (I ⊓ I') (J ⊓ J') ∧ H ⊓ H' = (I ⊓ I') ⊓ (J ⊓ J')) ↔
      (IsCoprime I J ∧ H = I ⊓ J) ∧ (IsCoprime I' J' ∧ H' = I' ⊓ J') := by
  let A : Fin 2 → Ideal B := Fin.cases I (fun _ ↦ I')
  let B' : Fin 2 → Ideal B := Fin.cases J (fun _ ↦ J')
  let C : Fin 2 → Ideal B := Fin.cases H (fun _ ↦ H')
  have hAB : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ Finset.univ, i ≠ j →
      IsCoprime (A i) (B' j) := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hIJ'
    · exact hI'J
    · exact (h rfl).elim
  have hAC : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ Finset.univ, i ≠ j →
      IsCoprime (A i) (C j) := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hIH'
    · exact hI'H
    · exact (h rfl).elim
  have hBC : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ Finset.univ, i ≠ j →
      IsCoprime (B' i) (C j) := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hJH'
    · exact hJ'H
    · exact (h rfl).elim
  have h := disjointUnionCondition_iff_of_separated Finset.univ A B' C hAB hAC hBC
  simp [Finset.univ_fin2] at h
  exact h

variable (S : Type u) [CommRing S] (n m n' m' : ℕ)

local notation "L" => unionGraphLengths n m
local notation "R" => unionGraphLengths n' m'
local notation "Z" => (separatedHilbertTriplesOpen S L R : Scheme)

private abbrev unionGraphToBase (n m : ℕ) :
    (hilbertDisjointPairOpen S n m : Scheme) ⟶ Spec (CommRingCat.of S) :=
  hilbertUnionGraphMap S n m ≫ hilbertTripleToBase S n m (n + m)

/-- The map to two ambient triples given by the pair of disjoint-union graphs. -/
abbrev hilbertUnionGraphProductMap :
    pullback (unionGraphToBase S n m) (unionGraphToBase S n' m') ⟶
      twoHilbertTriples S L R :=
  pullback.map _ _ _ _ (hilbertUnionGraphMap S n m) (hilbertUnionGraphMap S n' m')
    (𝟙 _) (Category.comp_id _) (Category.comp_id _)

@[reassoc (attr := simp)]
theorem hilbertUnionGraphProductMap_fst :
    hilbertUnionGraphProductMap S n m n' m' ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ hilbertUnionGraphMap S n m := by
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem hilbertUnionGraphProductMap_snd :
    hilbertUnionGraphProductMap S n m n' m' ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ hilbertUnionGraphMap S n' m' := by
  exact pullback.lift_snd _ _ _

instance : Mono (hilbertUnionGraphProductMap S n m n' m') := by
  constructor
  intro W a b hab
  apply pullback.hom_ext
  · apply (cancel_mono (hilbertUnionGraphMap S n m)).mp
    simpa only [Category.assoc, hilbertUnionGraphProductMap_fst] using
      congrArg (· ≫ pullback.fst _ _) hab
  · apply (cancel_mono (hilbertUnionGraphMap S n' m')).mp
    simpa only [Category.assoc, hilbertUnionGraphProductMap_snd] using
      congrArg (· ≫ pullback.snd _ _) hab

private theorem graphProduct_factor_iff {A : Type u} [CommRing A]
    (x : Spec (CommRingCat.of A) ⟶ twoHilbertTriples S L R) :
    (∃ z, z ≫ hilbertUnionGraphProductMap S n m n' m' = x) ↔
    (∃ z, z ≫ hilbertUnionGraphMap S n m = x ≫ pullback.fst _ _) ∧
    (∃ z, z ≫ hilbertUnionGraphMap S n' m' = x ≫ pullback.snd _ _) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨⟨z ≫ pullback.fst _ _, by
      simpa only [Category.assoc, hilbertUnionGraphProductMap_fst] using
        congrArg (· ≫ pullback.fst _ _) hz⟩,
      ⟨z ≫ pullback.snd _ _, by
      simpa only [Category.assoc, hilbertUnionGraphProductMap_snd] using
        congrArg (· ≫ pullback.snd _ _) hz⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h : a ≫ unionGraphToBase S n m = b ≫ unionGraphToBase S n' m' := by
      calc
        _ = (x ≫ pullback.fst _ _) ≫ hilbertTripleToBase S n m (n + m) := by
          rw [← Category.assoc a, ha]
        _ = (x ≫ pullback.snd _ _) ≫ hilbertTripleToBase S n' m' (n' + m') :=
          (Category.assoc x _ _).trans
            ((congrArg (x ≫ ·) pullback.condition).trans (Category.assoc x _ _).symm)
        _ = _ := by rw [← Category.assoc b, hb]
    refine ⟨pullback.lift a b h, ?_⟩
    apply pullback.hom_ext
    · simpa only [Category.assoc, hilbertUnionGraphProductMap_fst, pullback.lift_fst_assoc] using ha
    · simpa only [Category.assoc, hilbertUnionGraphProductMap_snd, pullback.lift_snd_assoc] using hb

/-- On affine points of the separation open, factoring the merged triple
through the global disjoint graph is equivalent to factoring the two
separated triples through the product of the disjoint graphs. -/
theorem separatedUnionGraph_factor_iff {A : Type u} [CommRing A]
    (x : Spec (CommRingCat.of A) ⟶ Z) :
    (∃ z, z ≫ hilbertUnionGraphMap S (n + n') (m + m') =
      x ≫ separatedUnionGraphAmbient S n m n' m') ↔
    (∃ z, z ≫ hilbertUnionGraphProductMap S n m n' m' =
      x ≫ separatedHilbertToTwoTriples S L R) := by
  let x₀ := x ≫ separatedHilbertToTwoTriples S L R
  let xL := x₀ ≫ pullback.fst (tripleProductToBase (hilbertFactors S L))
    (tripleProductToBase (hilbertFactors S R))
  let xR := x₀ ≫ pullback.snd (tripleProductToBase (hilbertFactors S L))
    (tripleProductToBase (hilbertFactors S R))
  let b := xL ≫ hilbertTripleToBase S n m (n + m)
  let : Algebra S A := (Spec.preimage b).hom.toAlgebra
  have hb : b = Spec.algebraMap S A := (Spec.map_preimage b).symm
  have hbR : xR ≫ hilbertTripleToBase S n' m' (n' + m') = Spec.algebraMap S A :=
    (Category.assoc x₀ _ _).trans ((congrArg (x₀ ≫ ·)
      (pullback.condition
        (f := tripleProductToBase (hilbertFactors S L))
        (g := tripleProductToBase (hilbertFactors S R))).symm).trans
          ((Category.assoc x₀ _ _).symm.trans hb))
  obtain ⟨F, G, H, hL⟩ := exists_hilbertFamilyTriple_eq S (n := n) (m := m) (l := n + m) xL hb
  obtain ⟨F', G', H', hR⟩ := exists_hilbertFamilyTriple_eq S (n := n') (m := m') (l := n' + m') xR hbR
  let U := unionGraphFamilies F G H
  let V := unionGraphFamilies F' G' H'
  have hU (i : Fin 3) : x ≫ separatedHilbertToTwoTriples S L R ≫
      pullback.fst _ _ ≫ tripleProjection (hilbertFactors S L) i =
      familyToHilbert S (U i) := by
    simpa [xL, x₀, U, Category.assoc, hilbertFamilyTriple_comp_projection] using
      congrArg (· ≫ tripleProjection (hilbertFactors S L) i) hL.symm
  have hV (i : Fin 3) : x ≫ separatedHilbertToTwoTriples S L R ≫
      pullback.snd _ _ ≫ tripleProjection (hilbertFactors S R) i =
      familyToHilbert S (V i) := by
    simpa [xR, x₀, V, Category.assoc, hilbertFamilyTriple_comp_projection] using
      congrArg (· ≫ tripleProjection (hilbertFactors S R) i) hR.symm
  have hc := separatedHilbert_coprime_of_projections S U V x hU hV
  let W : ∀ i, AffineFamily PlaneVar A (unionGraphLengths (n + n') (m + m') i) :=
    fun i ↦ unionGraphLengths_add n m n' m' i ▸ (U i).disjointUnion (V i) (hc i i)
  let F₀ : AffineFamily PlaneVar A (n + n') := W 0
  let G₀ : AffineFamily PlaneVar A (m + m') := W 1
  let H₀ : AffineFamily PlaneVar A ((n + n') + (m + m')) := W 2
  have hTot : x ≫ separatedUnionGraphAmbient S n m n' m' = hilbertFamilyTriple S F₀ G₀ H₀ := by
    apply tripleProduct_hom_ext (hilbertFactors S (unionGraphLengths (n + n') (m + m')))
    intro i
    rw [hilbertFamilyTriple_comp_projection S F₀ G₀ H₀ i]
    simp only [separatedUnionGraphAmbient, Category.assoc, mergeLengthCast,
      tripleMap_comp_projection]
    have hMerge := congrArg (· ≫ eqToHom (congrArg (hilbertScheme S)
      (unionGraphLengths_add n m n' m' i)))
      (separatedHilbertUnion_on_affine S U V x i (hU i) (hV i) (hc i i))
    simp only [Category.assoc] at hMerge
    rw [hMerge, familyToHilbert_cast S (unionGraphLengths_add n m n' m' i)]
    fin_cases i <;> rfl
  rw [hTot, hilbertUnionGraph_factor_iff, graphProduct_factor_iff]
  change _ ↔
    (∃ z, z ≫ hilbertUnionGraphMap S n m = xL) ∧
    (∃ z, z ≫ hilbertUnionGraphMap S n' m' = xR)
  rw [← hL, ← hR, hilbertUnionGraph_factor_iff, hilbertUnionGraph_factor_iff]
  have hW (i : Fin 3) : (W i).ideal = (U i).ideal ⊓ (V i).ideal :=
    (AffineFamily.cast_ideal (unionGraphLengths_add n m n' m' i)
      ((U i).disjointUnion (V i) (hc i i))).trans rfl
  change (IsCoprime (W 0).ideal (W 1).ideal ∧
      (W 2).ideal = (W 0).ideal ⊓ (W 1).ideal) ↔ _
  rw [hW 0, hW 1, hW 2]
  exact twoBlockCondition _ _ _ _ _ _ (hc 0 1) (hc 1 0).symm
    (hc 0 2) (hc 2 0).symm (hc 1 2) (hc 2 1).symm

end QtSelection.Geometry.MonomialChart.Atlas
