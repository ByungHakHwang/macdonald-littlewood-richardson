import QtSelection.Geometry.HamiltonianFlow.HilbertDisjointUnion
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Empty

/-!
# Affine points of disjoint Hilbert unions

This description uses affine families and holds also when an input has
length zero.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S]
variable {R : Type u} [CommRing R] [Algebra S R]

/-- The affine point represented by a plane family of any length. -/
def familyToHilbert {n : ℕ} (F : AffineFamily PlaneVar R n) :
    Spec (CommRingCat.of R) ⟶ hilbertScheme S n :=
  ((hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S R) F).val

@[reassoc (attr := simp)]
theorem familyToHilbert_over_base {n : ℕ} (F : AffineFamily PlaneVar R n) :
    familyToHilbert S F ≫ hilbertToBase S n = Spec.algebraMap S R :=
  ((hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S R) F).property

theorem familyToHilbert_injective {n : ℕ} :
    Function.Injective (familyToHilbert (R := R) S (n := n)) := by
  intro F G h
  have H := ConcreteCategory.bijective_of_isIso
    ((hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S R))
  exact H.injective (Subtype.ext h)

theorem exists_familyToHilbert_eq {n : ℕ} (p : Spec (CommRingCat.of R) ⟶ hilbertScheme S n)
    (hp : p ≫ hilbertToBase S n = Spec.algebraMap S R) :
    ∃ F : AffineFamily PlaneVar R n, familyToHilbert S F = p := by
  have H := ConcreteCategory.bijective_of_isIso
    ((hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S R))
  obtain ⟨F, hF⟩ := H.surjective ⟨p, hp⟩
  exact ⟨F, congrArg Subtype.val hF⟩

@[reassoc]
theorem familyToHilbert_cast {n m : ℕ} (h : n = m) (F : AffineFamily PlaneVar R n) :
    familyToHilbert S F ≫ eqToHom (congrArg (hilbertScheme S) h) =
      familyToHilbert S (h ▸ F) := by
  subst m
  simp

/-- Classify an affine pair of families on the product of Hilbert schemes. -/
def hilbertFamilyPair {n m : ℕ} (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) : Spec (CommRingCat.of R) ⟶ hilbertInputPair S n m :=
  pullback.lift (familyToHilbert S F) (familyToHilbert S G) (by simp)

@[reassoc (attr := simp)]
theorem hilbertFamilyPair_fst {n m : ℕ} (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) :
    hilbertFamilyPair S F G ≫ pullback.fst _ _ = familyToHilbert S F :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem hilbertFamilyPair_snd {n m : ℕ} (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) :
    hilbertFamilyPair S F G ≫ pullback.snd _ _ = familyToHilbert S G :=
  pullback.lift_snd _ _ _

/-- The disjoint-pair open pulls back to the disjoint locus of the families. -/
theorem hilbertFamilyPair_preimage_disjoint {n m : ℕ} (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) :
    hilbertFamilyPair S F G ⁻¹ᵁ hilbertDisjointPairOpen S n m = F.disjointOpen G := by
  have aux (h : IsCoprime F.ideal G.ideal) : F.disjointOpen G = ⊤ :=
    top_unique fun p _ ↦ (AffineFamily.isCoprime_iff_forall_mem_disjointLocus F G).mp h p
  cases m with
  | zero =>
    rw [hilbertDisjointPairOpen, Scheme.Hom.preimage_top,
      aux (Ideal.isCoprime_iff_sup_eq.mpr (by rw [G.ideal_eq_top_of_length_zero, sup_top_eq]))]
  | succ m =>
    cases n with
    | zero =>
      rw [hilbertDisjointPairOpen, Scheme.Hom.preimage_top,
        aux (Ideal.isCoprime_iff_sup_eq.mpr (by rw [F.ideal_eq_top_of_length_zero, top_sup_eq]))]
    | succ n =>
      exact familyPairToFerrers_preimage_disjointPairOpen (S := S) _ _ F G

/-- Comaximal families define a point of the disjoint open. -/
def hilbertFamilyDisjointPair {n m : ℕ} (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : IsCoprime F.ideal G.ideal) :
    Spec (CommRingCat.of R) ⟶ (hilbertDisjointPairOpen S n m : Scheme) :=
  IsOpenImmersion.lift (hilbertDisjointPairOpen S n m).ι (hilbertFamilyPair S F G) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    change p ∈ hilbertFamilyPair S F G ⁻¹ᵁ hilbertDisjointPairOpen S n m
    rw [hilbertFamilyPair_preimage_disjoint]
    exact (AffineFamily.isCoprime_iff_forall_mem_disjointLocus F G).mp h p)

@[reassoc (attr := simp)]
theorem hilbertFamilyDisjointPair_comp_ι {n m : ℕ} (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : IsCoprime F.ideal G.ideal) :
    hilbertFamilyDisjointPair S F G h ≫ (hilbertDisjointPairOpen S n m).ι =
      hilbertFamilyPair S F G :=
  IsOpenImmersion.lift_fac _ _ _

/-- The scheme union morphism represents the union of comaximal ideals. -/
@[reassoc]
theorem hilbertFamilyDisjointPair_union {n m : ℕ} (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : IsCoprime F.ideal G.ideal) :
    hilbertFamilyDisjointPair S F G h ≫ hilbertDisjointUnion S n m =
      familyToHilbert S (F.disjointUnion G h) := by
  cases m with
  | zero =>
    rw [hilbertDisjointUnion, hilbertFamilyDisjointPair_comp_ι_assoc, hilbertFamilyPair_fst]
    congr 1
    apply AffineFamily.ext
    rw [AffineFamily.disjointUnion_ideal, G.ideal_eq_top_of_length_zero, inf_top_eq]
  | succ m =>
    cases n with
    | zero =>
      rw [hilbertDisjointUnion, hilbertFamilyDisjointPair_comp_ι_assoc,
        hilbertFamilyPair_snd_assoc, familyToHilbert_cast S (Nat.zero_add (m + 1)).symm G]
      apply congrArg (familyToHilbert S)
      apply AffineFamily.ext
      rw [AffineFamily.cast_ideal (Nat.zero_add (m + 1)).symm G, AffineFamily.disjointUnion_ideal, F.ideal_eq_top_of_length_zero,
        top_inf_eq]
    | succ n =>
      have hPair : hilbertFamilyDisjointPair S F G h =
          familyPairToDisjointOpen (S := S) (Nat.succ_pos n) (Nat.succ_pos m) F G h := by
        apply (cancel_mono (disjointPairOpen S (Nat.succ_pos n) (Nat.succ_pos m)).ι).mp
        exact (hilbertFamilyDisjointPair_comp_ι S F G h).trans
          (familyPairToDisjointOpen_comp (Nat.succ_pos n) (Nat.succ_pos m) F G h).symm
      rw [hPair]
      exact familyPairToDisjointOpen_comp_globalUnionToFerrers _ _ F G h _

end QtSelection.Geometry.MonomialChart.Atlas
