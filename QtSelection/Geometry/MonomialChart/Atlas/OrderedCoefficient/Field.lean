import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.AffineRepresentability
import QtSelection.Geometry.CycleForm.Split
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Field-valued points of the ordered coefficient fibre product
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

theorem exists_orderedCycle_eq {R : Type u} {n : ℕ} (C : Multiset (R × R))
    (hc : C.card = n) : ∃ p : OrderedLabel.{u} n → R × R, orderedCycle p = C := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep C
  have hLen : l.length = n := hc
  let e : OrderedLabel.{u} n ≃ Fin l.length := Equiv.ulift.trans (finCongr hLen.symm)
  refine ⟨l.get ∘ e, ?_⟩
  rw [orderedCycle, ← Multiset.map_map, Multiset.map_univ_val_equiv e, Finset.val_univ_fin,
    Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]
  rfl

variable (S : Type u) [CommRing S] {K : Type u} [Field K] [Algebra S K] {n : ℕ}

/-- Every field-valued Hilbert point over the coefficient ring factors through a Ferrers chart. -/
theorem exists_ferrersFieldChartPoint (hn : 0 < n)
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn)
    (hf : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S K))) :
    ∃ (D : FerrersIndex.{u} n) (g : CoordinateRing S (ferrersWords D) →ₐ[S] K),
      f = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ferrersChartInclusion S hn D := by
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn f hf
  obtain ⟨D, hD, hB⟩ := F.exists_field_ferrers_basis
  let E : FerrersIndex.{u} n := ⟨⟨D, hD⟩⟩
  let hBasis := hasMonomialBasis_ferrersWords E hB
  exact ⟨E, basisChartPoint F E hBasis, hF.symm.trans (familyToFerrers_of_basis hn F E hBasis)⟩

/-- The point `f` has a lift to the ordered coefficient fibre product with labels `p`. -/
abbrev HasOrderedCoefficientLift (hn : 0 < n)
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn) (p : OrderedLabel.{u} n → K × K) : Prop :=
  ∃ q : Spec (CommRingCat.of K) ⟶ orderedCoefficientFiberProduct S hn,
    q ≫ pullback.fst (ferrersCycleMap S hn) (orderedCycleMap S n) = f ∧
    q ≫ pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n) = orderedPointOf S p

theorem hasOrderedCoefficientLift_iff (hn : 0 < n)
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn) (p : OrderedLabel.{u} n → K × K) :
    HasOrderedCoefficientLift S hn f p ↔ f ≫ ferrersCycleMap S hn =
      orderedPointOf S p ≫ orderedCycleMap S n := by
  constructor
  · rintro ⟨q, hF, hP⟩
    rw [← hF, ← hP, Category.assoc, Category.assoc, pullback.condition]
  · intro h
    exact ⟨pullback.lift f (orderedPointOf S p) h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- A cycle expressed by rational coordinate pairs is uniquely determined by
the permitted ordered lifts of the chart point. -/
theorem hasOrderedCoefficientLift_chart_iff (hn : 0 < n) (D : FerrersIndex.{u} n)
    (g : CoordinateRing S (ferrersWords D) →ₐ[S] K) (p : OrderedLabel.{u} n → K × K)
    (C : Multiset (K × K)) (hC : (pointOfHom g).cycleForm = CycleForm.cyclePolynomial C) :
    HasOrderedCoefficientLift S hn
      (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ferrersChartInclusion S hn D) p ↔
    orderedCycle p = C :=
  (hasOrderedCoefficientLift_iff S hn _ p).trans (chartOrderedPoint_sameCycle_iff S hn D g p C hC)

/-- Over an algebraically closed field, a Hilbert point determines one multiset,
and its ordered lifts are exactly the enumerations of that multiset. -/
theorem existsUnique_orderedCoefficientCycle [IsAlgClosed K] (hn : 0 < n)
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn)
    (hf : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S K))) :
    ∃! C : Multiset (K × K), C.card = n ∧
      ∀ p : OrderedLabel.{u} n → K × K, HasOrderedCoefficientLift S hn f p ↔ orderedCycle p = C := by
  obtain ⟨D, g, rfl⟩ := exists_ferrersFieldChartPoint S hn f hf
  let P := pointOfHom g
  obtain ⟨C, hC, hForm⟩ := CycleForm.exists_cycle_of_commute P.x P.y P.commute
  have hCard : C.card = n := by simpa using hC
  have hLift (p : OrderedLabel.{u} n → K × K) :=
    hasOrderedCoefficientLift_chart_iff S hn D g p C hForm
  refine ⟨C, ⟨hCard, hLift⟩, ?_⟩
  intro C' h'
  obtain ⟨p, hp⟩ := exists_orderedCycle_eq C hCard
  exact ((h'.2 p).mp ((hLift p).mpr hp)).symm.trans hp

/-- A point over an algebraically closed field always has an ordered lift. -/
theorem exists_orderedCoefficientLift [IsAlgClosed K] (hn : 0 < n)
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn)
    (hf : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S K))) :
    ∃ p : OrderedLabel.{u} n → K × K, HasOrderedCoefficientLift S hn f p := by
  obtain ⟨C, ⟨hCard, hLift⟩, _⟩ := existsUnique_orderedCoefficientCycle S hn f hf
  obtain ⟨p, hp⟩ := exists_orderedCycle_eq C hCard
  exact ⟨p, (hLift p).mpr hp⟩

/-- The ordered coefficient projection is surjective on the underlying scheme. -/
instance orderedCoefficientFiberProduct_surjective (hn : 0 < n) :
    Surjective (pullback.fst (ferrersCycleMap S hn) (orderedCycleMap S n)) := by
  constructor
  intro x
  let H := ferrersScheme S hn
  let Kx := H.residueField x
  let L := AlgebraicClosure Kx
  let ρ : Spec (CommRingCat.of L) ⟶ Spec Kx :=
    Spec.map (CommRingCat.ofHom (algebraMap Kx L))
  let f := ρ ≫ H.fromSpecResidueField x
  let _ : Algebra S L := (Spec.preimage (f ≫ ferrersToBase S hn)).hom.toAlgebra
  have hf : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S L)) :=
    (Spec.map_preimage _).symm
  obtain ⟨p, q, hq, _⟩ := exists_orderedCoefficientLift S hn f hf
  let a : Spec (CommRingCat.of L) := ⟨⊥, Ideal.isPrime_bot⟩
  have hPoint : f a = x := by
    unfold f
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  exact ⟨q a, (congrArg (fun g : Spec (CommRingCat.of L) ⟶ H ↦ g a) hq).trans hPoint⟩

end QtSelection.Geometry.MonomialChart.Atlas
