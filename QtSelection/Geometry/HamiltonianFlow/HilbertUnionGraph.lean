import QtSelection.Geometry.HamiltonianFlow.HilbertUnionAffinePoints
import QtSelection.Geometry.HamiltonianFlow.ThreefoldFibreProduct

/-!
# Disjoint-union graph and its affine points in every length
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S]

/-- The structure map of the product of two plane Hilbert schemes. -/
abbrev hilbertInputPairToBase (n m : ℕ) :
    hilbertInputPair S n m ⟶ Spec (CommRingCat.of S) :=
  pullback.fst _ _ ≫ hilbertToBase S n

/-- The three lengths of the factors of a Hilbert triple. -/
abbrev hilbertTripleLengths (n m l : ℕ) (i : Fin 3) : ℕ :=
  Fin.cases n (Fin.cases m (fun _ ↦ l)) i

/-- The two input lengths and the output length of the union graph. -/
abbrev unionGraphLengths (n m : ℕ) : Fin 3 → ℕ := hilbertTripleLengths n m (n + m)

/-- The product of three plane Hilbert schemes over their common base. -/
abbrev hilbertTriple (n m l : ℕ) : Scheme.{u} :=
  tripleProduct (fun i ↦ hilbertToBase S (hilbertTripleLengths n m l i))

/-- The structure map of the product of three plane Hilbert schemes. -/
abbrev hilbertTripleToBase (n m l : ℕ) :
    hilbertTriple S n m l ⟶ Spec (CommRingCat.of S) :=
  tripleProductToBase (fun i ↦ hilbertToBase S (hilbertTripleLengths n m l i))

/-- Disjoint union as a graph in the product of the three Hilbert schemes. -/
def hilbertUnionGraphMap (n m : ℕ) :
    (hilbertDisjointPairOpen S n m : Scheme) ⟶ hilbertTriple S n m (n + m) :=
  pullback.lift (hilbertDisjointPairOpen S n m).ι (hilbertDisjointUnion S n m)
    (hilbertDisjointUnion_over_base S n m).symm

@[reassoc (attr := simp)]
theorem hilbertUnionGraphMap_fst (n m : ℕ) :
    hilbertUnionGraphMap S n m ≫ pullback.fst _ _ =
      (hilbertDisjointPairOpen S n m).ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem hilbertUnionGraphMap_snd (n m : ℕ) :
    hilbertUnionGraphMap S n m ≫ pullback.snd _ _ = hilbertDisjointUnion S n m :=
  pullback.lift_snd _ _ _

instance (n m : ℕ) : Mono (hilbertUnionGraphMap S n m) := by
  have : Mono (hilbertUnionGraphMap S n m ≫ pullback.fst _ _) := by
    rw [hilbertUnionGraphMap_fst]
    exact inferInstanceAs (Mono (hilbertDisjointPairOpen S n m).ι)
  exact mono_of_mono _ (pullback.fst _ _)

/-- The structure morphism of the all-length schematic union graph. -/
abbrev hilbertUnionGraphClosureToBase (n m : ℕ) :
    (hilbertUnionGraphMap S n m).image ⟶ Spec (CommRingCat.of S) :=
  (hilbertUnionGraphMap S n m).imageι ≫ hilbertTripleToBase S n m (n + m)

instance [IsNoetherianRing S] (n m : ℕ) :
    LocallyOfFinitePresentation (hilbertUnionGraphClosureToBase S n m) := by
  let f := hilbertTripleToBase S n m (n + m)
  let : LocallyOfFinitePresentation f := inferInstance
  let : IsLocallyNoetherian (hilbertTriple S n m (n + m)) :=
    LocallyOfFiniteType.isLocallyNoetherian f
  exact inferInstanceAs (LocallyOfFinitePresentation ((hilbertUnionGraphMap S n m).imageι ≫ f))

variable {R : Type u} [CommRing R] [Algebra S R] {n m l : ℕ}

/-- The point of the triple product represented by three affine families. -/
def hilbertFamilyTriple (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R l) :
    Spec (CommRingCat.of R) ⟶ hilbertTriple S n m l :=
  pullback.lift (hilbertFamilyPair S F G) (familyToHilbert S H) (by
    change hilbertFamilyPair S F G ≫ hilbertInputPairToBase S n m =
      familyToHilbert S H ≫ hilbertToBase S l
    simp)

@[reassoc (attr := simp)]
theorem hilbertFamilyTriple_fst (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R l) :
    hilbertFamilyTriple S F G H ≫ pullback.fst _ _ = hilbertFamilyPair S F G :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem hilbertFamilyTriple_snd (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R l) :
    hilbertFamilyTriple S F G H ≫ pullback.snd _ _ = familyToHilbert S H :=
  pullback.lift_snd _ _ _

/-- An affine point over the coefficient ring is represented by a triple of families. -/
theorem exists_hilbertFamilyTriple_eq (x : Spec (CommRingCat.of R) ⟶ hilbertTriple S n m l)
    (hx : x ≫ hilbertTripleToBase S n m l = Spec.algebraMap S R) :
    ∃ (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
      (H : AffineFamily PlaneVar R l), hilbertFamilyTriple S F G H = x := by
  let a := x ≫ pullback.fst (hilbertInputPairToBase S n m) (hilbertToBase S l)
  have ha : a ≫ hilbertInputPairToBase S n m = Spec.algebraMap S R :=
    (Category.assoc x _ _).trans hx
  let b := x ≫ pullback.snd (hilbertInputPairToBase S n m) (hilbertToBase S l)
  have hb : b ≫ hilbertToBase S l = Spec.algebraMap S R :=
    (Category.assoc x _ _).trans ((congrArg (x ≫ ·)
      (pullback.condition (f := hilbertInputPairToBase S n m) (g := hilbertToBase S l)).symm).trans hx)
  obtain ⟨F, hF⟩ := exists_familyToHilbert_eq S (a ≫ pullback.fst _ _) (by
    rw [Category.assoc]; exact ha)
  obtain ⟨G, hG⟩ := exists_familyToHilbert_eq S (a ≫ pullback.snd _ _) (by
    rw [Category.assoc, ← pullback.condition]; exact ha)
  obtain ⟨H, hH⟩ := exists_familyToHilbert_eq S b hb
  refine ⟨F, G, H, ?_⟩
  apply pullback.hom_ext
  · rw [hilbertFamilyTriple_fst]
    apply pullback.hom_ext
    · rw [hilbertFamilyPair_fst]
      exact hF
    · rw [hilbertFamilyPair_snd]
      exact hG
  · rw [hilbertFamilyTriple_snd]
    exact hH

/-- Factoring an affine triple through the disjoint-union graph is exactly
comaximality of the input ideals and the intersection equation for the output. -/
theorem hilbertUnionGraph_factor_iff (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (H : AffineFamily PlaneVar R (n + m)) :
    (∃ a : Spec (CommRingCat.of R) ⟶ (hilbertDisjointPairOpen S n m : Scheme),
      a ≫ hilbertUnionGraphMap S n m = hilbertFamilyTriple S F G H) ↔
      IsCoprime F.ideal G.ideal ∧ H.ideal = F.ideal ⊓ G.ideal := by
  constructor
  · rintro ⟨a, ha⟩
    have hIn : a ≫ (hilbertDisjointPairOpen S n m).ι = hilbertFamilyPair S F G := by
      calc
        _ = a ≫ hilbertUnionGraphMap S n m ≫ pullback.fst _ _ :=
          congrArg (a ≫ ·) (hilbertUnionGraphMap_fst S n m).symm
        _ = (a ≫ hilbertUnionGraphMap S n m) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
        _ = hilbertFamilyTriple S F G H ≫ pullback.fst _ _ := congrArg (· ≫ _) ha
        _ = _ := hilbertFamilyTriple_fst S F G H
    have hc : IsCoprime F.ideal G.ideal := by
      apply (AffineFamily.isCoprime_iff_forall_mem_disjointLocus F G).mpr
      intro p
      change p ∈ F.disjointOpen G
      rw [← hilbertFamilyPair_preimage_disjoint S F G, ← hIn]
      exact (a p).property
    have hEq : a = hilbertFamilyDisjointPair S F G hc := by
      rw [← cancel_mono (hilbertDisjointPairOpen S n m).ι, hilbertFamilyDisjointPair_comp_ι]
      exact hIn
    have hOut' : a ≫ hilbertDisjointUnion S n m = familyToHilbert S H := by
      calc
        _ = a ≫ hilbertUnionGraphMap S n m ≫ pullback.snd _ _ :=
          congrArg (a ≫ ·) (hilbertUnionGraphMap_snd S n m).symm
        _ = (a ≫ hilbertUnionGraphMap S n m) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm
        _ = hilbertFamilyTriple S F G H ≫ pullback.snd _ _ := congrArg (· ≫ _) ha
        _ = _ := hilbertFamilyTriple_snd S F G H
    have hOut : familyToHilbert S (F.disjointUnion G hc) = familyToHilbert S H := by
      rw [hEq, hilbertFamilyDisjointPair_union] at hOut'
      exact hOut'
    exact ⟨hc, congrArg AffineFamily.ideal ((familyToHilbert_injective S) hOut.symm)⟩
  · rintro ⟨hc, hH⟩
    refine ⟨hilbertFamilyDisjointPair S F G hc, ?_⟩
    have h : H = F.disjointUnion G hc := AffineFamily.ext hH
    subst H
    apply pullback.hom_ext
    · simp only [Category.assoc, hilbertUnionGraphMap_fst, hilbertFamilyTriple_fst]
      exact hilbertFamilyDisjointPair_comp_ι S F G hc
    · simp only [Category.assoc, hilbertUnionGraphMap_snd, hilbertFamilyTriple_snd]
      exact hilbertFamilyDisjointPair_union S F G hc

end QtSelection.Geometry.MonomialChart.Atlas
