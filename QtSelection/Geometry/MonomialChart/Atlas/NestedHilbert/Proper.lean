import QtSelection.Geometry.AffineFamily.ValuationExtension
import QtSelection.Geometry.MonomialChart.Atlas.HilbertProperties
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.UniversalProperty
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Properness of the nested Hilbert projection

A family over a valuation ring and a nested subfamily over the fraction field
extend by contraction of the generic ideal. The valuative criterion then gives
properness of the projection to the larger Hilbert scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n m : ℕ)

/-- Forget the smaller family in a nested pair. -/
def nestedHilbertSecondProjection : nestedHilbertScheme S n m ⟶ hilbertScheme S m :=
  nestedHilbertInclusion S n m ≫ pullback.snd (hilbertToBase S n) (hilbertToBase S m)

instance : QuasiCompact (nestedHilbertSecondProjection S n m) := by
  unfold nestedHilbertSecondProjection
  infer_instance

instance : IsSeparated (nestedHilbertSecondProjection S n m) := by
  unfold nestedHilbertSecondProjection
  infer_instance

instance : LocallyOfFiniteType (nestedHilbertSecondProjection S n m) := by
  unfold nestedHilbertSecondProjection
  infer_instance

private theorem nestedHilbertAmbient_hom_ext {R : Type u} [CommRing R]
    (f g : Spec (CommRingCat.of R) ⟶ nestedHilbertAmbient S n m)
    (h₂ : f ≫ pullback.snd (hilbertToBase S n) (hilbertToBase S m) =
      g ≫ pullback.snd (hilbertToBase S n) (hilbertToBase S m))
    (h₁ : nestedHilbertFirstFamily S n m f = nestedHilbertFirstFamily S n m g) : f = g := by
  refine pullback.hom_ext ?_ h₂
  apply familyOfAffineHilbertPoint_injective_of_overBase
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
      ← Category.assoc, h₂]
  · exact h₁

/-- The projection to the containing family satisfies the existence part of
the valuative criterion. -/
theorem nestedHilbertSecondProjection_valuativeExistence :
    ValuativeCriterion.Existence (nestedHilbertSecondProjection S n m) := by
  intro d
  let ι := nestedHilbertInclusion S n m
  let p₁ := pullback.fst (hilbertToBase S n) (hilbertToBase S m)
  let p₂ := pullback.snd (hilbertToBase S n) (hilbertToBase S m)
  let a := Spec.map (CommRingCat.ofHom (algebraMap d.R d.K))
  let f := d.i₁ ≫ ι
  let F := nestedHilbertFirstFamily S n m f
  let G := familyOfAffineHilbertPoint S m d.i₂
  have h₂ : f ≫ p₂ = a ≫ d.i₂ := by
    change (d.i₁ ≫ ι) ≫ p₂ = _
    rw [Category.assoc]
    exact d.commSq.w
  have hG : nestedHilbertSecondFamily S n m f = G.baseChange (algebraMap d.R d.K) := by
    unfold nestedHilbertSecondFamily
    rw [h₂]
    exact familyOfAffineHilbertPoint_baseChange S m d.i₂ (algebraMap d.R d.K)
  have hcontains : (G.baseChange (algebraMap d.R d.K)).ideal ≤ F.ideal := by
    rw [← hG]
    apply (nestedHilbertIdeal_le_ker_iff_contains S n m f).mp
    rw [← nestedHilbertInclusion_ker]
    exact d.i₁.le_ker_comp ι
  obtain ⟨F₀, hF₀, hgeneric⟩ := AffineFamily.exists_valuationExtension G F hcontains
  let _ : Algebra S d.R := (Spec.preimage (d.i₂ ≫ hilbertToBase S m)).hom.toAlgebra
  have hbase : d.i₂ ≫ hilbertToBase S m =
      Spec.map (CommRingCat.ofHom (algebraMap S d.R)) := (Spec.map_preimage _).symm
  let i₀ := (hilbertFamilyNaturalIso S n).hom.app (CommAlgCat.of S d.R) F₀
  let j : Spec (CommRingCat.of d.R) ⟶ nestedHilbertAmbient S n m :=
    pullback.lift i₀.val d.i₂ (i₀.property.trans hbase.symm)
  have hj₁ : j ≫ p₁ = i₀.val := pullback.lift_fst _ _ _
  have hj₂ : j ≫ p₂ = d.i₂ := pullback.lift_snd _ _ _
  have hJF : nestedHilbertFirstFamily S n m j = F₀ := by
    unfold nestedHilbertFirstFamily
    rw [hj₁]
    exact familyOfAffineHilbertPoint_eq_of_classifying S n i₀.val F₀ rfl
  have hJG : nestedHilbertSecondFamily S n m j = G := by
    unfold nestedHilbertSecondFamily
    rw [hj₂]
  obtain ⟨l, hl, _⟩ := (nestedHilbert_existsUnique_affine_lift_iff S n m j).mpr
    (by rw [hJF, hJG]; exact hF₀)
  apply CommSq.HasLift.mk'
  refine ⟨l, ?_, ?_⟩
  · apply (cancel_mono ι).mp
    change (a ≫ l) ≫ ι = f
    rw [Category.assoc, hl]
    apply nestedHilbertAmbient_hom_ext S n m (a ≫ j) f
    · rw [Category.assoc, hj₂, h₂]
    · rw [nestedHilbertFirstFamily_baseChange, hJF]
      exact hgeneric
  · change l ≫ ι ≫ p₂ = d.i₂
    rw [← Category.assoc, hl, hj₂]

/-- The projection from the nested Hilbert scheme to the containing
Hilbert scheme is proper. -/
instance nestedHilbertSecondProjection_isProper :
    IsProper (nestedHilbertSecondProjection S n m) :=
  IsProper.of_valuativeCriterion (nestedHilbertSecondProjection S n m) <|
    ValuativeCriterion.iff.mpr
      ⟨nestedHilbertSecondProjection_valuativeExistence S n m,
        IsSeparated.valuativeCriterion (nestedHilbertSecondProjection S n m)⟩

end QtSelection.Geometry.MonomialChart.Atlas
