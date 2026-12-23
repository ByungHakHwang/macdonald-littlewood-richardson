import QtSelection.Geometry.AffineFamily.FiniteUnion
import QtSelection.Geometry.AffineFamily.Small
import QtSelection.Geometry.Punctual.OriginDimension
import QtSelection.Geometry.Punctual.TranslationCycle
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FieldBlocks

/-!
# Fields of definition of punctual support blocks
-/

open AlgebraicGeometry Function

namespace QtSelection.Geometry

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

namespace AffineFamily

/-- A family is defined over a subfield if it comes from a family over that
field by extending coefficients. -/
def IsDefinedOver {σ : Type*} {n : ℕ} (F : AffineFamily σ L n) (E : IntermediateField K L) : Prop :=
  ∃ G : AffineFamily σ E n, G.baseChange (algebraMap E L) = F

/-- Pairwise disjoint families defined over one field have their union over
that field. -/
theorem finiteDisjointUnion_isDefinedOver {σ ι : Type*} [Fintype ι] {d : ι → ℕ}
    (F : ∀ i, AffineFamily σ L (d i)) (h : Pairwise (IsCoprime on fun i ↦ (F i).ideal))
    (E : IntermediateField K L) (hE : ∀ i, (F i).IsDefinedOver E) :
    (finiteDisjointUnion F h).IsDefinedOver E := by
  choose G hG using hE
  have hC : Pairwise (IsCoprime on fun i ↦ (G i).ideal) := by
    intro i j hij
    apply (baseChange_coprime_iff_of_field (L := L) (G i) (G j)).mp
    rw [hG i, hG j]
    exact h hij
  refine ⟨finiteDisjointUnion G hC, ?_⟩
  rw [baseChange_finiteDisjointUnion]
  apply AffineFamily.ext
  change (⨅ i, ((G i).baseChange (algebraMap E L)).ideal) = ⨅ i, (F i).ideal
  simp only [hG]

end AffineFamily

namespace MonomialChart.Atlas

open Representable QuadraticChart CycleForm Punctual

variable {n : ℕ}

/-- Translation by coordinates in the field of definition preserves the
field of definition. -/
theorem planeTranslation_isDefinedOver (F : AffineFamily PlaneVar L n)
    (E : IntermediateField K L) (hF : F.IsDefinedOver E) (c : L × L)
    (hx : c.1 ∈ E) (hy : c.2 ∈ E) :
    (F.coordinateChange (planeTranslation c)).IsDefinedOver E := by
  obtain ⟨G, hG⟩ := hF
  let c' : E × E := (⟨c.1, hx⟩, ⟨c.2, hy⟩)
  refine ⟨G.coordinateChange (planeTranslation c'), ?_⟩
  have h := G.coordinateChange_baseChange (RingHom.id E) (algebraMap E L) (planeTranslation c')
  have hc' : (algebraMap E L c'.1, algebraMap E L c'.2) = c := Prod.ext rfl rfl
  simpa only [PolynomialCoordinateChange.extend_id, RingHom.comp_id, extend_planeTranslation,
    hG, hc'] using h

/-- The image of a Ferrers chart evaluation generates a field of definition
for the represented family. -/
theorem chartAffineFamily_isDefinedOver (hn : 0 < n) (D : FerrersIndex.{u} n)
    (f : CoordinateRing K (ferrersWords D) →ₐ[K] L) (E : IntermediateField K L)
    (hE : ∀ a, f a ∈ E) :
    (chartAffineFamily f (by simp : Fintype.card (OrderedLabel.{u} n) = n)).IsDefinedOver E := by
  let fE : CoordinateRing K (ferrersWords D) →ₐ[K] E := f.codRestrict E.toSubalgebra hE
  let a : E →ₐ[K] L := E.val
  have ha : a.comp fE = f := AlgHom.val_comp_codRestrict f E.toSubalgebra hE
  let hCard : Fintype.card (OrderedLabel.{u} n) = n := by simp
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  refine ⟨chartAffineFamily fE hCard, ?_⟩
  have h := chartAffineFamily_comp a fE hCard (i := i) hi
  rw [ha] at h
  exact h.symm

variable [Infinite K]

/-- A punctual family at the origin is defined over the image of an affine
parameter ring of dimension at most its length minus one. -/
theorem exists_punctualOrigin_parameterRing (F : AffineFamily PlaneVar L n)
    (hForm : planeFamilyForm F = Polynomial.X ^ n) :
    ∃ (B : CommAlgCat.{u} K), Algebra.FiniteType K B ∧ ringKrullDim B ≤ (n - 1 : ℕ) ∧
      ∃ f : B →ₐ[K] L, ∀ E : IntermediateField K L,
        Set.range f ⊆ E → F.IsDefinedOver E := by
  classical
  cases n with
  | zero =>
    refine ⟨CommAlgCat.of K K, inferInstance, by simp, Algebra.ofId K L, ?_⟩
    intro E _
    exact ⟨AffineFamily.empty, Subsingleton.elim _ _⟩
  | succ n =>
    let hn : 0 < n + 1 := Nat.succ_pos n
    obtain ⟨D₀, hD, hBasis⟩ := F.exists_field_ferrers_basis
    let D : FerrersIndex.{u} (n + 1) := ⟨⟨D₀, hD⟩⟩
    let f := basisChartPoint (S := K) F D (hasMonomialBasis_ferrersWords D hBasis)
    let hCard : Fintype.card (OrderedLabel.{u} (n + 1)) = n + 1 := by simp
    have hF : chartAffineFamily f hCard = F := by
      apply AffineFamily.ext
      exact basisChartPoint_ideal (S := K) F D (hasMonomialBasis_ferrersWords D hBasis)
    have hZero : orderedPointForm (fun _ : OrderedLabel.{u} (n + 1) ↦ ((0, 0) : L × L)) =
        Polynomial.X ^ (n + 1) := by
      rw [orderedPointForm_eq_diagonal, CycleForm.form_diagonal]
      simp
    have hForm' : (pointOfHom f).cycleForm = orderedPointForm
        (fun _ : OrderedLabel.{u} (n + 1) ↦ ((0, 0) : L × L)) := by
      rw [← planeFamilyForm_chartAffineFamily, hF, hForm, hZero]
    let B := CoordinateRing K (ferrersWords D) ⧸ punctualCycleIdeal K D
    have hKer := (punctualCycleIdeal_le_ker_iff K D f).mpr hForm'
    let q : CoordinateRing K (ferrersWords D) →ₐ[K] B := Ideal.Quotient.mkₐ K _
    let g : B →ₐ[K] L := Ideal.Quotient.liftₐ (punctualCycleIdeal K D) f hKer
    refine ⟨CommAlgCat.of K B, inferInstance, ringKrullDim_punctualCycleChart_le K hn D, g, ?_⟩
    intro E hE
    rw [← hF]
    apply chartAffineFamily_isDefinedOver hn D f E
    intro b
    exact hE ⟨q b, rfl⟩

theorem planeFamilyForm_translation (F : AffineFamily PlaneVar L n) (c : L × L) :
    planeFamilyForm (F.coordinateChange (planeTranslation c)) =
      (planeFamilyForm F).comp (Polynomial.X - Polynomial.C (CycleForm.linearForm c)) := by
  let G := F.coordinateChange (planeTranslation c)
  let B := Module.finBasis L (Plane (R := L) ⧸ F.ideal)
  change planeQuotientForm G.ideal = (planeQuotientForm F.ideal).comp
    (Polynomial.X - Polynomial.C (CycleForm.linearForm c))
  rw [planeQuotientForm_eq_of_basis G.ideal
    (B.map (F.coordinateChangeQuotientEquiv (planeTranslation c)).toLinearEquiv),
    planeQuotientForm_eq_of_basis F.ideal B]
  exact translatedFamily_formOfAlgebra F B c

/-- Over an arbitrary centre, a punctual family descends to the field of a
bounded parameter ring together with the two centre coordinates. -/
theorem exists_punctualCentre_parameterRing (F : AffineFamily PlaneVar L n) (c : L × L)
    (hForm : planeFamilyForm F = cyclePolynomial (Multiset.replicate n c)) :
    ∃ (B : CommAlgCat.{u} K), Algebra.FiniteType K B ∧ ringKrullDim B ≤ (n - 1 : ℕ) ∧
      ∃ f : B →ₐ[K] L, ∀ E : IntermediateField K L,
        Set.range f ⊆ E → c.1 ∈ E → c.2 ∈ E → F.IsDefinedOver E := by
  let negC : L × L := (-c.1, -c.2)
  let G := F.coordinateChange (planeTranslation negC)
  have hG : planeFamilyForm G = Polynomial.X ^ n := by
    rw [planeFamilyForm_translation, hForm]
    have hL : CycleForm.linearForm negC = -CycleForm.linearForm c := by
      simp [CycleForm.linearForm, negC]
      ring
    simp only [CycleForm.cyclePolynomial, Multiset.map_replicate, Multiset.prod_replicate,
      hL, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, map_neg, sub_neg_eq_add, add_sub_cancel_right]
  obtain ⟨B, hB, hDim, f, hF⟩ := exists_punctualOrigin_parameterRing (K := K) G hG
  refine ⟨B, hB, hDim, f, fun E hE hc₁ hc₂ ↦ ?_⟩
  have hG' := planeTranslation_isDefinedOver G E (hF E hE) c hc₁ hc₂
  have hInv : (planeTranslation negC).symm = planeTranslation c := by
    rw [planeTranslation_symm]
    simp [negC]
  rw [← hInv] at hG'
  change (F.coordinateChange (planeTranslation negC)).coordinateChange (planeTranslation negC).symm
    |>.IsDefinedOver E at hG'
  rwa [F.coordinateChange_symm] at hG'

end MonomialChart.Atlas

end QtSelection.Geometry
