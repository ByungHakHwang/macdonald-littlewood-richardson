import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SchemeForward

/-!
# Ideals over distinct ordered points

For a geometric point of the isospectral scheme with distinct ordered labels,
the underlying Hilbert family is the reduced union of the labelled points.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart MvPolynomial CycleForm

universe u

variable {K : Type u} [Field K] {n : ℕ}

private def planePointCoordinates (p : K × K) : PlaneVar → K
  | .x => p.1
  | .y => p.2

/-- The kernel of evaluation at a point of the affine plane. -/
abbrev planePointIdeal (p : K × K) : Ideal (Plane (R := K)) :=
  AffineFamily.pointIdeal (planePointCoordinates p)

private theorem planePointIdeal_isMaximal (p : K × K) : (planePointIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun k ↦ ⟨C k, aeval_C _ _⟩)

private theorem planePointIdeal_injective : Function.Injective (planePointIdeal (K := K)) := by
  intro p q h
  have he := AffineFamily.ofPoint_injective
    (AffineFamily.ext h : AffineFamily.ofPoint (planePointCoordinates p) =
      AffineFamily.ofPoint (planePointCoordinates q))
  exact Prod.ext (congrFun he .x) (congrFun he .y)

/-- The coordinate ring of the union of finitely many distinct labelled points
is a product of copies of the field, via evaluation. -/
def orderedPlanePointQuotientEquiv (p : OrderedLabel.{u} n → K × K)
    (hp : Function.Injective p) :
    (Plane (R := K) ⧸ ⨅ i, planePointIdeal (p i)) ≃ₐ[K] (OrderedLabel.{u} n → K) := by
  let e : (Plane (R := K) ⧸ ⨅ i, planePointIdeal (p i)) ≃ₐ[K]
      (∀ i, Plane (R := K) ⧸ planePointIdeal (p i)) :=
    { __ := Ideal.quotientInfRingEquivPiQuotient _ (fun i j hij ↦
        Ideal.isCoprime_iff_sup_eq.mpr
          ((planePointIdeal_isMaximal (p i)).coprime_of_ne (planePointIdeal_isMaximal (p j))
            (fun h ↦ hij (hp (planePointIdeal_injective h)))))
      commutes' := by intro k; rfl }
  exact e.trans (AlgEquiv.piCongrRight
    fun i ↦ AffineFamily.pointQuotientEquiv (planePointCoordinates (p i)))

@[simp]
theorem orderedPlanePointQuotientEquiv_mk (p : OrderedLabel.{u} n → K × K)
    (hp : Function.Injective p) (f : Plane (R := K)) (i : OrderedLabel.{u} n) :
    orderedPlanePointQuotientEquiv p hp (Ideal.Quotient.mk _ f) i =
      eval (fun | .x => (p i).1 | .y => (p i).2) f :=
  rfl

/-- A degree-`n` plane family with an ordered cycle of `n` distinct points
is cut out by the intersection of their evaluation ideals. -/
theorem ideal_eq_iInf_planePointIdeal_of_cycleForm [IsAlgClosed K]
    (F : AffineFamily PlaneVar K n) (p : OrderedLabel.{u} n → K × K)
    (hp : Function.Injective p) (hForm : planeFamilyForm F = orderedPointForm p) :
    F.ideal = ⨅ i, planePointIdeal (p i) := by
  let J : Ideal (Plane (R := K)) := ⨅ i, planePointIdeal (p i)
  have hFJ : F.ideal ≤ J := by
    refine le_iInf fun i f hf ↦ ?_
    have hi : p i ∈ orderedCycle p := Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    exact eval_eq_zero_of_mem_cyclePolynomial F.ideal
      (Module.finBasis K (Plane (R := K) ⧸ F.ideal)) hForm hi hf
  let e := orderedPlanePointQuotientEquiv p hp
  let g : (Plane (R := K) ⧸ F.ideal) →ₐ[K] (OrderedLabel.{u} n → K) :=
    e.toAlgHom.comp (Ideal.Quotient.factorₐ K hFJ)
  have hDimF : Module.finrank K (Plane (R := K) ⧸ F.ideal) = n := by
    have h := F.rankAtStalk_eq ⟨⊥, Ideal.isPrime_bot⟩
    rwa [Module.rankAtStalk_eq_finrank_of_free] at h
  have hDimP : Module.finrank K (OrderedLabel.{u} n → K) = n := by
    rw [Module.finrank_pi_fintype]
    simp
  have hgSurj : Function.Surjective g :=
    e.surjective.comp (Ideal.Quotient.factor_surjective hFJ)
  have hgInj : Function.Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hDimF.trans hDimP.symm) (f := g.toLinearMap)).mpr hgSurj
  refine le_antisymm hFJ fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hgInj ?_)
  change g (Ideal.Quotient.mk F.ideal f) = g 0
  rw [map_zero]
  change e (Ideal.Quotient.mk J f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

variable (S : Type u) [CommRing S] [Algebra ℚ S] [Algebra S K] [IsAlgClosed K]

theorem ideal_eq_iInf_planePointIdeal_of_isospectralLift (hn : 0 < n)
    (F : AffineFamily PlaneVar K n) (p : OrderedLabel.{u} n → K × K)
    (hp : Function.Injective p)
    (hLift : HasIsospectralLift S hn (familyToFerrers (S := S) hn F) p) :
    F.ideal = ⨅ i, planePointIdeal (p i) :=
  ideal_eq_iInf_planePointIdeal_of_cycleForm F p hp
    ((hasIsospectralLift_family_iff S hn F p).mp hLift)

/-- The Hilbert projection over distinct geometric labels is the ideal of the
corresponding reduced point configuration. -/
theorem exists_familyToFerrers_eq_of_isospectral_distinct (hn : 0 < n)
    (x : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S hn)
    (p : OrderedLabel.{u} n → K × K) (hp : Function.Injective p)
    (hP : x ≫ isospectralToOrderedPoints S hn = orderedPointOf S p) :
    ∃ F : AffineFamily PlaneVar K n,
      familyToFerrers (S := S) hn F = x ≫ isospectralToHilbert S hn ∧
        F.ideal = ⨅ i, planePointIdeal (p i) := by
  have hBase : (x ≫ isospectralToHilbert S hn) ≫ ferrersToBase S hn =
      Spec.map (CommRingCat.ofHom (algebraMap S K)) := by
    rw [Category.assoc]
    change x ≫ isospectralToBase S hn = _
    rw [← isospectralToOrderedPoints_comp_toBase, ← Category.assoc, hP, orderedPointOf_comp_toBase]
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn _ hBase
  exact ⟨F, hF, ideal_eq_iInf_planePointIdeal_of_isospectralLift S hn F p hp ⟨x, hF.symm, hP⟩⟩

end QtSelection.Geometry.MonomialChart.Atlas
