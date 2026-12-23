import QtSelection.ContentRule.Readings
import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphClosure
import QtSelection.Geometry.HamiltonianFlow.SeparatedHilbertAffinePoints
import QtSelection.Geometry.HamiltonianFlow.PositiveHilbertUnionGraph
import QtSelection.Geometry.AffineFamily.CoordinateChange.Scheme

/-!
# Points of the closure of the union graph

A triple of plane families over a `ℂ`-algebra gives a point of the closure of the union graph
when its point of the product of the three Hilbert schemes factors through the closure. Such
points are stable under change of the base and under coordinate changes of the plane over `ℂ`.
Two such triples whose families are disjoint give such a point of the disjoint unions, since
near separated points the closure is the product of the two closures. Finally, a triple over `A`
is such a point if its base changes along a jointly injective family of maps are.
-/

noncomputable section

namespace QtSelection.ContentRule

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Geometry Geometry.MonomialChart.Atlas Geometry.HamiltonianFlow Geometry.Replication
open Geometry.QuadraticChart (PlaneVar)

set_option backward.isDefEq.respectTransparency false

section Named

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra ℂ A] [Algebra ℂ A'] {n m l : ℕ}

/-- Three families give a point of the closure of the union graph. -/
private def NamedClosurePoint (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (H : AffineFamily PlaneVar A (n + m)) : Prop :=
  ∃ a : Spec (CommRingCat.of A) ⟶ (hilbertUnionGraphMap ℂ n m).image,
    a ≫ (hilbertUnionGraphMap ℂ n m).imageι = hilbertFamilyTriple ℂ F G H

private theorem familyToHilbert_natural (F : AffineFamily PlaneVar A l) (f : A →ₐ[ℂ] A') :
    familyToHilbert ℂ (F.baseChange f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ familyToHilbert ℂ F :=
  congrArg Subtype.val <| congrArg (fun g ↦ g F) <|
    (hilbertFamilyNaturalIso ℂ l).hom.naturality (CommAlgCat.ofHom f)

private theorem hilbertFamilyTriple_natural (F : AffineFamily PlaneVar A n)
    (G : AffineFamily PlaneVar A m) (H : AffineFamily PlaneVar A l) (f : A →ₐ[ℂ] A') :
    hilbertFamilyTriple ℂ (F.baseChange f.toRingHom) (G.baseChange f.toRingHom)
        (H.baseChange f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ hilbertFamilyTriple ℂ F G H := by
  apply pullback.hom_ext
  · rw [Category.assoc, hilbertFamilyTriple_fst, hilbertFamilyTriple_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, hilbertFamilyPair_fst, hilbertFamilyPair_fst, familyToHilbert_natural]
    · rw [Category.assoc, hilbertFamilyPair_snd, hilbertFamilyPair_snd, familyToHilbert_natural]
  · rw [Category.assoc, hilbertFamilyTriple_snd, hilbertFamilyTriple_snd, familyToHilbert_natural]

variable {F : AffineFamily PlaneVar A n} {G : AffineFamily PlaneVar A m}
  {H : AffineFamily PlaneVar A (n + m)}

/-- Closure points are stable under a change of the base. -/
private theorem NamedClosurePoint.baseChange (h : NamedClosurePoint F G H) (f : A →ₐ[ℂ] A') :
    NamedClosurePoint (F.baseChange f.toRingHom) (G.baseChange f.toRingHom)
      (H.baseChange f.toRingHom) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a, by
    rw [Category.assoc, ha, hilbertFamilyTriple_natural]⟩

private theorem map_inf_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I J : Ideal R) : (I ⊓ J).map e.toRingHom = I.map e.toRingHom ⊓ J.map e.toRingHom := by
  change (I ⊓ J).map (e : R →+* S) = I.map (e : R →+* S) ⊓ J.map (e : R →+* S)
  rw [Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv,
    Ideal.comap_inf]

private theorem hilbertFamilyTriple_compare (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
    (H : AffineFamily PlaneVar A (n + m)) :
    hilbertFamilyTriple ℂ F G H ≫
        eqToHom (hilbertTriple_eq_unionGraphAmbient ℂ hn hm (Nat.add_pos_left hn m)) =
      familyTripleToFerrers (S := ℂ) hn hm F G H := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m =>
      change hilbertFamilyTriple ℂ F G H ≫ 𝟙 _ = _
      rw [Category.comp_id]
      apply pullback.hom_ext
      · calc
          _ = hilbertFamilyPair ℂ F G := hilbertFamilyTriple_fst ℂ F G H
          _ = familyPairToFerrers hn hm F G := by
            apply pullback.hom_ext
            · exact (hilbertFamilyPair_fst ℂ F G).trans (familyPairToFerrers_fst hn hm F G).symm
            · exact (hilbertFamilyPair_snd ℂ F G).trans (familyPairToFerrers_snd hn hm F G).symm
          _ = _ := (familyTripleToFerrers_fst hn hm F G H).symm
      · exact (hilbertFamilyTriple_snd ℂ F G H).trans (familyTripleToFerrers_snd hn hm F G H).symm

private theorem closurePoint_iff_factors (hn : 0 < n) (hm : 0 < m) :
    NamedClosurePoint F G H ↔ FactorsThroughUnionGraph (S := ℂ) hn hm F G H := by
  let hsum := Nat.add_pos_left hn m
  let e := eqToIso (hilbertUnionGraphClosure_eq_global ℂ hn hm hsum)
  let b := eqToIso (hilbertTriple_eq_unionGraphAmbient ℂ hn hm hsum)
  have hAmbient : e.hom ≫ (globalUnionGraphMap ℂ hn hm hsum).imageι =
      (hilbertUnionGraphMap ℂ n m).imageι ≫ b.hom :=
    hilbertUnionGraphClosure_compare_ambient ℂ hn hm hsum
  have hPoint := hilbertFamilyTriple_compare hn hm F G H
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ≫ e.hom, ?_⟩
    change (z ≫ e.hom) ≫ _ = _
    rw [Category.assoc, hAmbient, ← Category.assoc, hz]
    exact hPoint
  · rintro ⟨z, hz⟩
    refine ⟨z ≫ e.inv, (cancel_mono b.hom).mp ?_⟩
    rw [Category.assoc, ← hAmbient, ← Category.assoc, Category.assoc z, e.inv_hom_id,
      Category.comp_id]
    exact hz.trans hPoint.symm

private theorem closurePoint_iff_of_empty (h0 : n = 0 ∨ m = 0) :
    NamedClosurePoint F G H ↔ H.ideal = F.ideal ⊓ G.ideal :=
  hilbertUnionGraphClosure_factor_iff_of_empty (K := ℂ) h0 F G H

/-- Closure points are stable under a coordinate change of the plane over `ℂ`. -/
private theorem NamedClosurePoint.coordinateChange (h : NamedClosurePoint F G H)
    (e : PlaneCoordinateAutomorphism ℂ) :
    NamedClosurePoint (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A) e))
      (G.coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A) e))
      (H.coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A) e)) := by
  by_cases h0 : n = 0 ∨ m = 0
  · rw [closurePoint_iff_of_empty h0] at h ⊢
    rw [AffineFamily.coordinateChange_ideal, AffineFamily.coordinateChange_ideal,
      AffineFamily.coordinateChange_ideal, h]
    exact map_inf_equiv (PolynomialCoordinateChange.extend (algebraMap ℂ A) e).toRingEquiv _ _
  · rw [not_or] at h0
    have hn := Nat.pos_of_ne_zero h0.1
    have hm := Nat.pos_of_ne_zero h0.2
    rw [closurePoint_iff_factors hn hm] at h ⊢
    exact h.coordinateChange hn hm F G H e


private theorem closurePoint_over_base
    {a : Spec (CommRingCat.of A) ⟶ (hilbertUnionGraphMap ℂ n m).image}
    (ha : a ≫ (hilbertUnionGraphMap ℂ n m).imageι = hilbertFamilyTriple ℂ F G H) :
    a ≫ hilbertUnionGraphClosureToBase ℂ n m = Spec.algebraMap ℂ A := by
  rw [← Category.assoc, ha]
  exact (hilbertFamilyTriple_fst_assoc ℂ _ _ _ _).trans <|
    (hilbertFamilyPair_fst_assoc ℂ _ _ _).trans (familyToHilbert_over_base ℂ _)

/-- Closure points of two triples whose families are disjoint give a closure point of the
disjoint unions. -/
private theorem NamedClosurePoint.disjointUnion {n' m' : ℕ} {F' : AffineFamily PlaneVar A n'}
    {G' : AffineFamily PlaneVar A m'} {H' : AffineFamily PlaneVar A (n' + m')}
    (h : NamedClosurePoint F G H) (h' : NamedClosurePoint F' G' H')
    (hc : ∀ i j, IsCoprime (unionGraphFamilies F G H i).ideal
      (unionGraphFamilies F' G' H' j).ideal) :
    NamedClosurePoint (F.disjointUnion F' (hc 0 0)) (G.disjointUnion G' (hc 1 1))
      (add_add_add_comm n m n' m' ▸ H.disjointUnion H' (hc 2 2)) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  let V := separatedHilbertToTwoTriples ℂ (unionGraphLengths n m) (unionGraphLengths n' m')
  let W := hilbertUnionGraphClosureProductι ℂ n m n' m'
  let M := separatedUnionGraphAmbient ℂ n m n' m'
  let inc := (hilbertUnionGraphMap ℂ (n + n') (m + m')).imageι
  obtain ⟨x, hxF, hxG⟩ := exists_separatedHilbert_point ℂ (unionGraphFamilies F G H)
    (unionGraphFamilies F' G' H') hc
  have hp' (i : Fin 3) : p ≫ (hilbertUnionGraphMap ℂ n m).imageι ≫
      tripleProjection (hilbertFactors ℂ (unionGraphLengths n m)) i =
        familyToHilbert ℂ (unionGraphFamilies F G H i) := by
    rw [← Category.assoc, hp, hilbertFamilyTriple_comp_projection]
  have hq' (i : Fin 3) : q ≫ (hilbertUnionGraphMap ℂ n' m').imageι ≫
      tripleProjection (hilbertFactors ℂ (unionGraphLengths n' m')) i =
        familyToHilbert ℂ (unionGraphFamilies F' G' H' i) := by
    rw [← Category.assoc, hq, hilbertFamilyTriple_comp_projection]
  let y := pullback.lift p q ((closurePoint_over_base hp).trans (closurePoint_over_base hq).symm)
  have hPair : x ≫ V = y ≫ W := by
    apply pullback.hom_ext
    · apply tripleProduct_hom_ext
      intro i
      simp only [Category.assoc]
      refine (hxF i).trans ((hp' i).symm.trans ?_)
      simp [y, W, Category.assoc]
    · apply tripleProduct_hom_ext
      intro i
      simp only [Category.assoc]
      refine (hxG i).trans ((hq' i).symm.trans ?_)
      simp [y, W, Category.assoc]
  let e := separatedUnionGraphClosureIso ℂ n m n' m'
  let z := pullback.lift x y hPair ≫ e.inv
  have hz : z ≫ pullback.snd M inc ≫ inc = x ≫ M := by
    have h1 : e.inv ≫ pullback.fst M inc = pullback.fst V W :=
      (Iso.inv_comp_eq e).mpr (separatedUnionGraphClosureIso_hom_fst ℂ n m n' m').symm
    rw [← pullback.condition, ← Category.assoc]
    simp only [z, Category.assoc, h1, pullback.lift_fst]
  refine ⟨z ≫ pullback.snd M inc, ?_⟩
  rw [Category.assoc, hz]
  apply tripleProduct_hom_ext
  intro i
  rw [hilbertFamilyTriple_comp_projection]
  have hMerged := separatedHilbertUnion_on_affine ℂ (unionGraphFamilies F G H)
    (unionGraphFamilies F' G' H') x i (hxF i) (hxG i) (hc i i)
  calc
    _ = (x ≫ separatedHilbertUnion ℂ (unionGraphLengths n m) (unionGraphLengths n' m') ≫
        tripleProjection (hilbertFactors ℂ (fun j ↦
          unionGraphLengths n m j + unionGraphLengths n' m' j)) i) ≫
          eqToHom (congrArg (hilbertScheme ℂ) (unionGraphLengths_add n m n' m' i)) := by
      simp only [M, separatedUnionGraphAmbient, mergeLengthCast, Category.assoc,
        tripleMap_comp_projection]
    _ = _ := by
      rw [hMerged, familyToHilbert_cast ℂ (unionGraphLengths_add n m n' m' i)]
      fin_cases i <;> rfl

/-- A triple of families is a closure point if its base changes along a jointly injective
family of maps are closure points. -/
private theorem NamedClosurePoint.of_baseChange {ι : Type} (f : ι → A →ₐ[ℂ] A')
    (hf : ∀ a : A, (∀ k, f k a = 0) → a = 0)
    (h : ∀ k, NamedClosurePoint (F.baseChange (f k).toRingHom) (G.baseChange (f k).toRingHom)
      (H.baseChange (f k).toRingHom)) : NamedClosurePoint F G H := by
  let j := (hilbertUnionGraphMap ℂ n m).imageι
  let P := hilbertFamilyTriple ℂ F G H
  have hinj : Function.Injective (pullback.snd j P).appTop.hom := by
    refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1
    rw [map_zero]
    refine hf _ fun k ↦ ?_
    obtain ⟨a, ha⟩ := h k
    rw [hilbertFamilyTriple_natural] at ha
    have ht := pullback.lift_snd a _ ha
    have h0 := congrArg (fun g ↦ (g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A')).hom) s) ht
    simp only [Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_naturality] at h0
    refine h0.symm.trans ?_
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of A')).hom
      ((pullback.lift a _ ha).appTop ((pullback.snd j P).appTop.hom s)) = 0
    rw [hs, map_zero, map_zero]
  have : IsIso (pullback.snd j P) := IsClosedImmersion.isIso_of_injective_of_isAffine hinj
  exact ⟨inv (pullback.snd j P) ≫ pullback.fst j P, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

end Named

section Plane

open MvPolynomial Replication RowPolynomials

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra ℂ A] [Algebra ℂ A'] {n m : ℕ}

/-- Three plane families give a point of the closure of the union graph. -/
def ClosurePoint (F : AffineFamily (Fin 2) A n) (G : AffineFamily (Fin 2) A m)
    (H : AffineFamily (Fin 2) A (n + m)) : Prop :=
  ∃ a : Spec (CommRingCat.of A) ⟶ (hilbertUnionGraphMap ℂ n m).image,
    a ≫ (hilbertUnionGraphMap ℂ n m).imageι = hilbertFamilyTriple ℂ (toNamedPlaneFamily F)
      (toNamedPlaneFamily G) (toNamedPlaneFamily H)

variable {F : AffineFamily (Fin 2) A n} {G : AffineFamily (Fin 2) A m}
  {H : AffineFamily (Fin 2) A (n + m)}

private theorem cast_toNamedPlaneFamily {R : Type} [CommRing R] {a b : ℕ} (e : a = b)
    (F : AffineFamily (Fin 2) R a) :
    (e ▸ toNamedPlaneFamily F : AffineFamily PlaneVar R b) = toNamedPlaneFamily (e ▸ F) := by
  subst e
  rfl

/-- The tangent vectors of the union graph are the closure points over the dual numbers. -/
theorem graphTangent_iff {T : DiagramTriple} {φ : DiagramTangentFamily ℂ T.diagram} :
    GraphTangent T φ ↔ ∃ h : T.output.card = T.left.card + T.right.card,
      ClosurePoint (tangentAffineFamily ℂ T.left (φ .left))
        (tangentAffineFamily ℂ T.right (φ .right))
        (h ▸ tangentAffineFamily ℂ T.output (φ .output)) := by
  refine exists_congr fun h ↦ ?_
  rw [ClosurePoint, ← cast_toNamedPlaneFamily]
  rfl

/-- Closure points are stable under a change of the base. -/
theorem ClosurePoint.baseChange (h : ClosurePoint F G H) (f : A →ₐ[ℂ] A') :
    ClosurePoint (F.baseChange f.toRingHom) (G.baseChange f.toRingHom)
      (H.baseChange f.toRingHom) := by
  have h' := NamedClosurePoint.baseChange h f
  rwa [toNamedPlaneFamily_baseChange, toNamedPlaneFamily_baseChange,
    toNamedPlaneFamily_baseChange] at h'

/-- Closure points can be transported along equal ideals and lengths. -/
theorem ClosurePoint.of_ideal_eq {n' m' : ℕ} (h : ClosurePoint F G H) (hn : n = n') (hm : m = m')
    {F' : AffineFamily (Fin 2) A n'} {G' : AffineFamily (Fin 2) A m'}
    {H' : AffineFamily (Fin 2) A (n' + m')} (hF : F'.ideal = F.ideal) (hG : G'.ideal = G.ideal)
    (hH : H'.ideal = H.ideal) : ClosurePoint F' G' H' := by
  subst hn hm
  obtain rfl : F' = F := AffineFamily.ext hF
  obtain rfl : G' = G := AffineFamily.ext hG
  obtain rfl : H' = H := AffineFamily.ext hH
  exact h

private theorem toNamedPlaneFamily_coordinateChange {l : ℕ} (F : AffineFamily (Fin 2) A l)
    (e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    toNamedPlaneFamily (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A) e)) =
      (toNamedPlaneFamily F).coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A)
        ((namedPlaneEquiv ℂ).symm.trans (e.trans (namedPlaneEquiv ℂ)))) := by
  apply AffineFamily.ext
  simp only [toNamedPlaneFamily_ideal, AffineFamily.coordinateChange_ideal, Ideal.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, ← MvPolynomial.algebraMap_eq]
    erw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
  · intro i
    have hn (p : MvPolynomial (Fin 2) ℂ) : namedPlaneEquiv A (MvPolynomial.map (algebraMap ℂ A) p) =
        MvPolynomial.map (algebraMap ℂ A) (namedPlaneEquiv ℂ p) := by
      simp only [namedPlaneEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.map_rename]
    have hx (j : Fin 2) : (namedPlaneEquiv ℂ).symm ((namedPlaneEquiv ℂ) (X j)) = X j :=
      (namedPlaneEquiv ℂ).symm_apply_apply _
    change namedPlaneEquiv A (PolynomialCoordinateChange.extend (algebraMap ℂ A) e (X i)) =
      PolynomialCoordinateChange.extend (algebraMap ℂ A) _ (namedPlaneEquiv A (X i))
    rw [PolynomialCoordinateChange.extend_X, hn]
    fin_cases i
    · rw [Fin.zero_eta, namedPlaneEquiv_X_zero, PolynomialCoordinateChange.extend_X,
        AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← namedPlaneEquiv_X_zero (R := ℂ), hx]
    · rw [Fin.mk_one, namedPlaneEquiv_X_one, PolynomialCoordinateChange.extend_X,
        AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← namedPlaneEquiv_X_one (R := ℂ), hx]

/-- Closure points are stable under a coordinate change of the plane over `ℂ`. -/
theorem ClosurePoint.coordinateChange (h : ClosurePoint F G H)
    (e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    ClosurePoint (F.coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A) e))
      (G.coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A) e))
      (H.coordinateChange (PolynomialCoordinateChange.extend (algebraMap ℂ A) e)) := by
  have h' := NamedClosurePoint.coordinateChange h
    ((namedPlaneEquiv ℂ).symm.trans (e.trans (namedPlaneEquiv ℂ)))
  rwa [← toNamedPlaneFamily_coordinateChange, ← toNamedPlaneFamily_coordinateChange,
    ← toNamedPlaneFamily_coordinateChange] at h'

/-- Closure points of two triples whose families are disjoint give a closure point of the
disjoint unions. -/
theorem ClosurePoint.disjointUnion {n' m' : ℕ} {F' : AffineFamily (Fin 2) A n'}
    {G' : AffineFamily (Fin 2) A m'} {H' : AffineFamily (Fin 2) A (n' + m')}
    (h : ClosurePoint F G H) (h' : ClosurePoint F' G' H')
    (hc : ∀ i j : Fin 3, IsCoprime (![F.ideal, G.ideal, H.ideal] i)
      (![F'.ideal, G'.ideal, H'.ideal] j)) :
    ClosurePoint (F.disjointUnion F' (hc 0 0)) (G.disjointUnion G' (hc 1 1))
      (add_add_add_comm n m n' m' ▸ H.disjointUnion H' (hc 2 2)) := by
  let e := (namedPlaneEquiv A).toRingHom
  have hc' (i j : Fin 3) : IsCoprime
      (unionGraphFamilies (toNamedPlaneFamily F) (toNamedPlaneFamily G)
        (toNamedPlaneFamily H) i).ideal
      (unionGraphFamilies (toNamedPlaneFamily F') (toNamedPlaneFamily G')
        (toNamedPlaneFamily H') j).ideal := by
    have := isCoprime_map e (hc i j)
    fin_cases i <;> fin_cases j <;> exact this
  have h'' := NamedClosurePoint.disjointUnion h h' hc'
  have hu {a b : ℕ} (X : AffineFamily (Fin 2) A a) (Y : AffineFamily (Fin 2) A b)
      (hXY : IsCoprime X.ideal Y.ideal) (hXY') :
      (toNamedPlaneFamily X).disjointUnion (toNamedPlaneFamily Y) hXY' =
        toNamedPlaneFamily (X.disjointUnion Y hXY) := by
    apply AffineFamily.ext
    simp only [AffineFamily.disjointUnion_ideal, toNamedPlaneFamily_ideal]
    exact (map_inf_equiv (namedPlaneEquiv A).toRingEquiv _ _).symm
  rw [hu, hu, hu, cast_toNamedPlaneFamily] at h''
  exact h''

/-- A triple of plane families is a closure point if its base changes along a jointly injective
family of maps are closure points. -/
theorem ClosurePoint.of_baseChange {ι : Type} (f : ι → A →ₐ[ℂ] A')
    (hf : ∀ a : A, (∀ k, f k a = 0) → a = 0)
    (h : ∀ k, ClosurePoint (F.baseChange (f k).toRingHom) (G.baseChange (f k).toRingHom)
      (H.baseChange (f k).toRingHom)) : ClosurePoint F G H := by
  refine NamedClosurePoint.of_baseChange f hf fun k ↦ ?_
  have h' := h k
  unfold ClosurePoint at h'
  rwa [← toNamedPlaneFamily_baseChange, ← toNamedPlaneFamily_baseChange,
    ← toNamedPlaneFamily_baseChange] at h'

end Plane

end QtSelection.ContentRule
