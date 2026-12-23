import QtSelection.Geometry.Punctual.NestedAxisSupportField
import QtSelection.Geometry.Punctual.NestedSupportFieldDescent

/-!
# Fields of definition on a common vertical coordinate

A simultaneous translation puts a consecutive ordered flag on the horizontal
axis. Adjoining the common vertical coordinate to a field of definition of
the translated pair increases the transcendence-degree bound by one.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart CycleForm Punctual

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

private theorem orderedAppend_map {n m : ℕ} {A B : Type*} (f : A → B)
    (p : OrderedLabel.{u} n → A) (q : OrderedLabel.{u} m → A) :
    orderedAppend (f ∘ p) (f ∘ q) = f ∘ orderedAppend p q := by
  funext j
  obtain ⟨j⟩ := j
  refine Fin.addCases ?_ ?_ j
  · intro j
    exact (orderedAppend_castAdd (f ∘ p) (f ∘ q) ⟨j⟩).trans
      (congrArg f (orderedAppend_castAdd p q ⟨j⟩).symm)
  · intro j
    exact (orderedAppend_natAdd (f ∘ p) (f ∘ q) ⟨j⟩).trans
      (congrArg f (orderedAppend_natAdd p q ⟨j⟩).symm)

private theorem isDefinedOver_of_le {σ : Type*} {n : ℕ} {E D : IntermediateField K L}
    (F : AffineFamily σ L n) (hF : F.IsDefinedOver E) (hED : E ≤ D) : F.IsDefinedOver D := by
  obtain ⟨G, hG⟩ := hF
  refine ⟨G.baseChange (IntermediateField.inclusion hED).toRingHom, ?_⟩
  rw [AffineFamily.baseChange_comp]
  exact hG

private theorem trdeg_adjoin_singleton_le (E : IntermediateField K L) (a : L) :
    Algebra.trdeg K (IntermediateField.adjoin E {a}) ≤ Algebra.trdeg K E + 1 := by
  let D := IntermediateField.adjoin E ({a} : Set L)
  let b : D := ⟨a, IntermediateField.subset_adjoin E _ (Set.mem_singleton a)⟩
  have hb : IntermediateField.adjoin E ({b} : Set D) = ⊤ := by
    apply (IntermediateField.map_injective D.val)
    change IntermediateField.lift (IntermediateField.adjoin E ({b} : Set D)) =
      IntermediateField.lift (⊤ : IntermediateField E D)
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  have hx : Set.range (fun _ : Unit ↦ b) = {b} := by simp
  have hD : Algebra.trdeg E D ≤ 1 := by
    have h := trdeg_le_card_of_isAlgebraic_adjoin_range (K := E) (F := D) (fun _ : Unit ↦ b)
      (by rw [hx, hb]; infer_instance)
    simpa using h
  let : FaithfulSMul E D := (faithfulSMul_iff_algebraMap_injective E D).mpr
    (algebraMap E D).injective
  rw [← trdeg_add_eq K E (A := D)]
  exact add_le_add_right hD _

private theorem isDefinedOver_of_translated {n : ℕ} (F : AffineFamily PlaneVar L n)
    (E : IntermediateField K L) (c : L) (hc : c ∈ E)
    (hF : (F.coordinateChange (planeTranslation (0, -c))).IsDefinedOver E) : F.IsDefinedOver E := by
  have hInv : (planeTranslation ((0, -c) : L × L)).symm = planeTranslation (0, c) := by simp
  have h := planeTranslation_isDefinedOver _ E hF (0, c) E.zero_mem hc
  rwa [← hInv, F.coordinateChange_symm] at h

variable [Infinite K] [CharZero L] [IsAlgClosed L]

/-- A consecutive ordered flag with a common vertical coordinate has a field
of definition of transcendence degree at most the larger length plus one. -/
theorem exists_nestedVerticalDiagonalOrderedSupport_fieldOfDefinition
    {n : ℕ} (F : AffineFamily PlaneVar L n) (G : AffineFamily PlaneVar L (n + 1))
    (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} 1 → L × L) (c : L)
    (hFG : G.ideal ≤ F.ideal) (hF : planeFamilyForm F = orderedPointForm p)
    (hG : planeFamilyForm G = orderedPointForm (orderedAppend p q))
    (hp : ∀ i, (p i).2 = c) (hq : ∀ i, (q i).2 = c) :
    ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ n + 2 ∧ F.IsDefinedOver E ∧ G.IsDefinedOver E := by
  let v : L × L := (0, -c)
  let shift (z : L × L) : L × L := (z.1 + v.1, z.2 + v.2)
  let F' := F.coordinateChange (planeTranslation v)
  let G' := G.coordinateChange (planeTranslation v)
  have hF' : planeFamilyForm F' = orderedPointForm (shift ∘ p) := by
    rw [planeFamilyForm_translation, hF]
    exact (orderedPointForm_translate p v).symm
  have hG' : planeFamilyForm G' = orderedPointForm (orderedAppend (shift ∘ p) (shift ∘ q)) := by
    rw [orderedAppend_map, planeFamilyForm_translation, hG]
    exact (orderedPointForm_translate (orderedAppend p q) v).symm
  have hp' (i : OrderedLabel.{u} n) : ((shift ∘ p) i).2 = 0 := by simp [shift, v, hp i]
  have hq' (i : OrderedLabel.{u} 1) : ((shift ∘ q) i).2 = 0 := by simp [shift, v, hq i]
  obtain ⟨E, hE, hEF, hEG⟩ := exists_nestedAxisOrderedSupport_fieldOfDefinition_of_punctual
    (exists_nestedPunctualCentre_parameterRing (K := K)) F' G' (shift ∘ p) (shift ∘ q)
    (Ideal.map_mono hFG) hF' hG' hp' hq'
  let D := (IntermediateField.adjoin E ({c} : Set L)).restrictScalars K
  have hc : c ∈ D := IntermediateField.subset_adjoin E _ (Set.mem_singleton c)
  have hED : E ≤ D := by
    intro z hz
    exact (IntermediateField.adjoin E ({c} : Set L)).algebraMap_mem ⟨z, hz⟩
  refine ⟨D, ?_, isDefinedOver_of_translated F D c hc (isDefinedOver_of_le F' hEF hED),
    isDefinedOver_of_translated G D c hc (isDefinedOver_of_le G' hEG hED)⟩
  change Algebra.trdeg K (IntermediateField.adjoin E ({c} : Set L)) ≤ n + 2
  exact (trdeg_adjoin_singleton_le E c).trans (by
    simpa only [add_assoc, one_add_one_eq_two] using add_le_add_left hE 1)

end QtSelection.Geometry.MonomialChart.Atlas
