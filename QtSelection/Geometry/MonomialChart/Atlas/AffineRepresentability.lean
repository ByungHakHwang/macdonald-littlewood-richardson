import QtSelection.Geometry.MonomialChart.Atlas.AffineDescent
import QtSelection.Geometry.MonomialChart.Representable.AffineFamily
import QtSelection.Geometry.AffineFamily.PrincipalFamilyDescent

/-!
# Affine representability of the Ferrers atlas

Local Ferrers points descend to one finite projective quotient ideal. This
recovers the original morphism, and a family is determined by its local ideals.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

universe u

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ}

local instance (priority := low) affineRepresentabilityAlgebra (r : R) :
    Algebra S (Localization.Away r) :=
  ((algebraMap R (Localization.Away r)).comp (algebraMap S R)).toAlgebra

/-- Two affine families admit Ferrers bases on a common principal neighbourhood of any prime. -/
theorem exists_common_principal_bases (F G : AffineFamily PlaneVar R n)
    (p : PrimeSpectrum R) :
    ∃ (r : R) (D E : FerrersIndex.{u} n), r ∉ p.asIdeal ∧
      HasMonomialBasis (ferrersWords D) (F.baseChange (algebraMap R (Localization.Away r))).ideal ∧
      HasMonomialBasis (ferrersWords E) (G.baseChange (algebraMap R (Localization.Away r))).ideal := by
  obtain ⟨D, hD, r, hr, hF⟩ := F.exists_away_ferrers_basis p
  obtain ⟨E, hE, s, hs, hG⟩ := G.exists_away_ferrers_basis p
  let D' : FerrersIndex.{u} n := ⟨⟨D, hD⟩⟩
  let E' : FerrersIndex.{u} n := ⟨⟨E, hE⟩⟩
  refine ⟨r * s, D', E', fun h ↦ (p.isPrime.mem_or_mem h).elim hr hs, ?_, ?_⟩
  · have h := (F.baseChange (algebraMap R (Localization.Away r))).hasMonomialBasis_baseChange
      (firstPrincipalRestriction r s) (ferrersWords D') (hasMonomialBasis_ferrersWords D' hF)
    rwa [F.baseChange_comp, firstPrincipalRestriction_comp] at h
  · have h := (G.baseChange (algebraMap R (Localization.Away s))).hasMonomialBasis_baseChange
      (secondPrincipalRestriction r s) (ferrersWords E') (hasMonomialBasis_ferrersWords E' hG)
    rwa [G.baseChange_comp, secondPrincipalRestriction_comp] at h

/-- The classifying morphism determines the affine quotient family. -/
theorem familyToFerrers_injective (hn : 0 < n) :
    Function.Injective (familyToFerrers (S := S) (R := R) hn) := by
  intro F G h
  choose r D E hr hF hG using exists_common_principal_bases F G
  obtain ⟨t, hCover⟩ := exists_finite_principal_subcover r (fun p ↦ ⟨p, hr p⟩)
  let s (j : ↥t) := r j.val
  let J (j : ↥t) := (F.baseChange (algebraMap R (Localization.Away (s j)))).ideal
  have hLocal (q : PrimeSpectrum R) :
      (F.baseChange (algebraMap R (Localization.Away (r q)))).ideal =
        (G.baseChange (algebraMap R (Localization.Away (r q)))).ideal := by
    rw [← basisChartPoint_ideal (S := S) _ (D q) (hF q),
      ← basisChartPoint_ideal (S := S) _ (E q) (hG q)]
    apply ideal_eq_of_pointInGlued_eq ferrersWords (ferrersWords_hasOne hn)
    rw [← familyToFerrers_restrict hn F _ _ (hF q), ← familyToFerrers_restrict hn G _ _ (hG q), h]
  apply AffineFamily.ext
  exact (AffineFamily.descendedIdeal_unique s hCover J F.ideal (fun _ ↦ rfl)).trans
    (AffineFamily.descendedIdeal_unique s hCover J G.ideal (fun j ↦ (hLocal j.val).symm)).symm

/-- Every affine morphism to the Ferrers scheme over the coefficient ring
comes from a finite projective plane quotient of the prescribed rank. -/
theorem exists_familyToFerrers_eq (hn : 0 < n)
    (f : Spec (CommRingCat.of R) ⟶ ferrersScheme S hn)
    (hf : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S R))) :
    ∃ F : AffineFamily PlaneVar R n, familyToFerrers (S := S) hn F = f := by
  obtain ⟨t, a, ha, hCover⟩ := exists_finite_principalChartPoints hn f hf
  let s (j : ↥t) := (a j).r
  let L (j : ↥t) : AffineFamily PlaneVar (Localization.Away (s j)) n :=
    (homEquivChartIdeal (a j).point).toAffineFamily
      (by rw [Fintype.card_ulift, Fintype.card_fin])
  have hCompat : AffineFamily.PrincipalIdealsCompatible s (fun j ↦ (L j).ideal) :=
    fun i j ↦ (a i).ideal_compatible (a j) (ha i) (ha j)
  let F := AffineFamily.gluePrincipalFamilies s hCover L hCompat
  refine ⟨F, (principalCoverOfSpanEqTop s hCover).hom_ext _ _ ?_⟩
  intro j
  have hLocal : F.baseChange (algebraMap R (Localization.Away (s j))) = L j :=
    AffineFamily.gluePrincipalFamilies_baseChange s hCover L hCompat j
  have hI : (F.baseChange (algebraMap R (Localization.Away (s j)))).ideal =
      (homEquivChartIdeal (a j).point).val := congrArg AffineFamily.ideal hLocal
  have hBasis : HasMonomialBasis (ferrersWords (a j).D)
      (F.baseChange (algebraMap R (Localization.Away (s j)))).ideal :=
    hI.symm ▸ (homEquivChartIdeal (a j).point).property
  have hPoint : basisChartPoint (S := S) (F.baseChange (algebraMap R (Localization.Away (s j))))
      (a j).D hBasis = (a j).point := by
    apply homEquivChartIdeal.injective
    apply Subtype.ext
    rw [basisChartPoint_ideal]
    exact hI
  change principalMap (s j) ≫ familyToFerrers (S := S) hn F = principalMap (s j) ≫ f
  rw [familyToFerrers_restrict hn F (s j) (a j).D hBasis, hPoint]
  exact ha j

/-- The fixed-length Ferrers scheme represents affine plane quotient families on affine bases. -/
def affineFamilyEquiv (hn : 0 < n) :
    AffineFamily PlaneVar R n ≃
      {f : Spec (CommRingCat.of R) ⟶ ferrersScheme S hn //
        f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S R))} :=
  Equiv.ofBijective (fun F ↦ ⟨familyToFerrers (S := S) hn F, familyToFerrers_over_base hn F⟩)
    ⟨fun _ _ h ↦ familyToFerrers_injective hn (congrArg Subtype.val h),
      fun q ↦ by
        obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn q.val q.property
        exact ⟨F, Subtype.ext hF⟩⟩

@[simp]
theorem affineFamilyEquiv_apply (hn : 0 < n) (F : AffineFamily PlaneVar R n) :
    (affineFamilyEquiv (S := S) hn F).val = familyToFerrers (S := S) hn F := rfl

/-- Finite projective plane quotient families on commutative coefficient algebras. -/
def affineFamilyFunctor (S : Type u) [CommRing S] (n : ℕ) : CommAlgCat.{u} S ⥤ Type u where
  obj A := AffineFamily PlaneVar A n
  map f := ↾fun F ↦ F.baseChange f.hom.toRingHom
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro F
    exact F.baseChange_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro F
    exact (F.baseChange_comp g.hom.toRingHom f.hom.toRingHom).symm

/-- The functor of affine points of a scheme over the coefficient ring. -/
def affinePointFunctor {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of S)) :
    CommAlgCat.{u} S ⥤ Type u where
  obj A := {f : Spec (CommRingCat.of A) ⟶ X //
    f ≫ π = Spec.map (CommRingCat.ofHom (algebraMap S A))}
  map g := ↾fun f ↦ ⟨Spec.map (CommRingCat.ofHom g.hom.toRingHom) ≫ f.val, by
    rw [Category.assoc, f.property]
    exact spec_algHom_comp_algebraMap g.hom⟩
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    change Spec.map (𝟙 (CommRingCat.of A)) ≫ f.val = f.val
    rw [Spec.map_id, Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (g.hom.toRingHom.comp f.hom.toRingHom)) ≫ p.val =
      Spec.map (CommRingCat.ofHom g.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ p.val
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- The two representing descriptions form a natural isomorphism on affine bases. -/
def affineFamilyNaturalIso (S : Type u) [CommRing S] (hn : 0 < n) :
    affineFamilyFunctor S n ≅ affinePointFunctor (ferrersToBase S hn) :=
  NatIso.ofComponents (fun A ↦ equivEquivIso (affineFamilyEquiv (S := S) (R := A) hn)) (by
    intro A B g
    apply ConcreteCategory.hom_ext
    intro F
    exact Subtype.ext (familyToFerrers_natural hn F g.hom))

end QtSelection.Geometry.MonomialChart.Atlas
