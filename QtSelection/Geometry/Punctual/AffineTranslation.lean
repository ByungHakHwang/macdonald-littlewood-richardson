import QtSelection.Geometry.Punctual.TranslationCycle
import QtSelection.Geometry.MonomialChart.Atlas.AffineRepresentability
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.HilbertChow

/-!
# Translation of an ordered Hilbert–Chow cycle on an affine base
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial QuadraticChart Representable

universe u

variable {S R T : Type u} [CommRing S] [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]
variable {n : ℕ}

/-- Adding the same pair to all labelled points translates the whole form. -/
theorem orderedPointForm_translate (p : OrderedLabel.{u} n → R × R) (c : R × R) :
    orderedPointForm (fun i ↦ ((p i).1 + c.1, (p i).2 + c.2)) =
      (orderedPointForm p).comp (Polynomial.X - Polynomial.C (CycleForm.linearForm c)) := by
  simp only [orderedPointForm_eq_diagonal]
  rw [← CycleForm.form_add_scalar]
  congr 1 <;> ext i j : 1 <;> by_cases e : i = j <;>
    simp [Matrix.scalar, e]

private theorem basisChartPoint_cycleForm_eq_from_basis {ι : Type*} [Fintype ι]
    [DecidableEq ι] (F : AffineFamily PlaneVar R n) (D : FerrersIndex.{u} n)
    (hB : HasMonomialBasis (ferrersWords D) F.ideal)
    (B : Module.Basis ι R (Plane (R := R) ⧸ F.ideal)) :
    (pointOfHom (basisChartPoint (S := S) F D hB)).cycleForm = CycleForm.formOfAlgebra B
      (Ideal.Quotient.mk F.ideal (X .x)) (Ideal.Quotient.mk F.ideal (X .y)) := by
  let P := pointOfHom (basisChartPoint (S := S) F D hB)
  have hI : P.toOperators.ideal = F.ideal := basisChartPoint_ideal (S := S) F D hB
  let e := Ideal.quotientEquivAlgOfEq R hI
  let B₀ := P.toOperators.quotientBasis
  have hEquiv := CycleForm.formOfAlgebra_mapEquiv e B₀
    (Ideal.Quotient.mk P.toOperators.ideal (X .x)) (Ideal.Quotient.mk P.toOperators.ideal (X .y))
  change P.cycleForm = _
  rw [P.cycleForm_eq_quotient]
  calc
    _ = CycleForm.formOfAlgebra (B₀.map e.toLinearEquiv)
        (Ideal.Quotient.mk F.ideal (X .x)) (Ideal.Quotient.mk F.ideal (X .y)) := hEquiv.symm
    _ = _ := CycleForm.formOfAlgebra_eq_of_frames _ B _ _

private theorem chartPoints_translated_cycleForm (F G : AffineFamily PlaneVar R n) (c : R × R)
    (h : G = F.coordinateChange (planeTranslation c))
    (D E : FerrersIndex.{u} n) (hD : HasMonomialBasis (ferrersWords D) F.ideal)
    (hE : HasMonomialBasis (ferrersWords E) G.ideal) :
    (pointOfHom (basisChartPoint (S := S) G E hE)).cycleForm =
      ((pointOfHom (basisChartPoint (S := S) F D hD)).cycleForm).comp
        (Polynomial.X - Polynomial.C (CycleForm.linearForm c)) := by
  subst G
  let B := Classical.choose hD
  rw [basisChartPoint_cycleForm_eq_from_basis F D hD B,
    basisChartPoint_cycleForm_eq_from_basis _ E hE
      (B.map (F.coordinateChangeQuotientEquiv (planeTranslation c)).toLinearEquiv)]
  exact translatedFamily_formOfAlgebra F B c

local instance (priority := low) translationAwayAlgebra (r : R) :
    Algebra S (Localization.Away r) :=
  ((algebraMap R (Localization.Away r)).comp (algebraMap S R)).toAlgebra

private abbrev principalTranslationFamily (F : AffineFamily PlaneVar R n) (r : R) :=
  F.baseChange (algebraMap R (Localization.Away r))

variable [Algebra ℚ S]

/-- Translating an affine family translates any ordered list representing its
Hilbert–Chow value, over arbitrary coefficient algebras. -/
theorem familyToFerrers_hilbertChow_planeTranslation (hn : 0 < n)
    (F : AffineFamily PlaneVar R n) (c : R × R) (p : OrderedLabel.{u} n → R × R)
    (h : familyToFerrers (S := S) hn F ≫ ferrersHilbertChow S hn =
      orderedPointOf S p ≫ orderedToSymmetricPointSpace S n) :
    (familyToFerrers (S := S) hn (F.coordinateChange (planeTranslation c))) ≫
        ferrersHilbertChow S hn =
      orderedPointOf S (fun i ↦ ((p i).1 + c.1, (p i).2 + c.2)) ≫
        orderedToSymmetricPointSpace S n := by
  let G := F.coordinateChange (planeTranslation c)
  choose r D E hr hF hG using exists_common_principal_bases F G
  let cover : (Spec (CommRingCat.of R)).OpenCover := {
    I₀ := PrimeSpectrum R
    X q := Spec (CommRingCat.of (Localization.Away (r q)))
    f q := principalMap (r q)
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_, fun _ ↦ inferInstance⟩
      intro q
      use q
      have hq : q ∈ (principalMap (r q)).opensRange := by
        rw [principalMap_opensRange]
        exact (PrimeSpectrum.mem_basicOpen _ _).mpr (hr q)
      exact hq }
  apply cover.hom_ext
  intro q
  change PrimeSpectrum R at q
  let A := Localization.Away (r q)
  let g : R →ₐ[S] A := ⟨algebraMap R A, fun _ ↦ rfl⟩
  let L := principalMap (r q)
  let F' := principalTranslationFamily F (r q)
  let G' := principalTranslationFamily G (r q)
  let p' (i : OrderedLabel.{u} n) := (g (p i).1, g (p i).2)
  let c' := (g c.1, g c.2)
  have hg : G' = F'.coordinateChange (planeTranslation c') := by
    change (F.coordinateChange (planeTranslation c)).baseChange g.toRingHom =
      (F.baseChange g.toRingHom).coordinateChange (planeTranslation (g.toRingHom c.1, g.toRingHom c.2))
    simpa only [PolynomialCoordinateChange.extend_id, RingHom.comp_id, extend_planeTranslation] using
      F.coordinateChange_baseChange (RingHom.id R) g.toRingHom (planeTranslation c)
  have hBefore : (pointOfHom (basisChartPoint (S := S) F' (D q) (hF q))).cycleForm =
      orderedPointForm p' := by
    apply (chartPoint_hilbertChow_eq_orderedPoint_iff S hn (D q) _ _).mp
    have hRestr := congrArg (fun f : Spec (CommRingCat.of R) ⟶ symmetricPointSpace S n ↦ L ≫ f) h
    simpa only [← Category.assoc, L, familyToFerrers_restrict hn F (r q) (D q) (hF q),
      show principalMap (r q) = Spec.map (CommRingCat.ofHom g.toRingHom) from rfl,
      orderedPointOf_natural] using hRestr
  have hAfter : (pointOfHom (basisChartPoint (S := S) G' (E q) (hG q))).cycleForm =
      orderedPointForm (fun i ↦ ((p' i).1 + c'.1, (p' i).2 + c'.2)) := by
    rw [chartPoints_translated_cycleForm F' G' c' hg (D q) (E q) (hF q) (hG q),
      hBefore, orderedPointForm_translate]
  have hChart := (chartPoint_hilbertChow_eq_orderedPoint_iff S hn (E q) _ _).mpr hAfter
  change L ≫ (familyToFerrers (S := S) hn G ≫ ferrersHilbertChow S hn) = _
  rw [← Category.assoc, familyToFerrers_restrict hn G (r q) (E q) (hG q)]
  rw [← Category.assoc]
  change _ = (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ orderedPointOf S _) ≫ _
  rw [orderedPointOf_natural]
  simpa only [map_add] using hChart

end QtSelection.Geometry.MonomialChart.Atlas
