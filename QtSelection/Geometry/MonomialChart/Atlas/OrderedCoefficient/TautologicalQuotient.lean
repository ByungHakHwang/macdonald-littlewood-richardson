import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Tautological

/-!
# The reduced ordered chart as a quotient of labelled tautological families
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
private abbrev labelledPolynomialRing (R : Type u) [CommRing R] (n : ℕ) :=
  MvPolynomial (OrderedLabel.{u} n × Bool) R

local notation "LabelledPolynomials" => labelledPolynomialRing ChartRing n
local notation "TensorChart" => orderedChartRing S D

/-- Insert the two variables of a tautological family at a given label. -/
def orderedChartLabelRename (i : OrderedLabel.{u} n) :
    Plane (R := ChartRing) →ₐ[ChartRing] LabelledPolynomials :=
  rename (fun | PlaneVar.x => (i, false) | PlaneVar.y => (i, true))

/-- Impose the tautological equations independently at each label. -/
def orderedChartLabelledIdeal : Ideal LabelledPolynomials :=
  ⨆ i, (orderedChartTautologicalIdeal S D).map (orderedChartLabelRename S D i).toRingHom

/-- The coordinate ring of the product of the labelled tautological families over a chart. -/
abbrev orderedChartLabelledRing := LabelledPolynomials ⧸ orderedChartLabelledIdeal S D

/-- Evaluate all labelled variables in the ordered coefficient chart. -/
def orderedChartPolynomialEval : LabelledPolynomials →+* TensorChart :=
  eval₂Hom (orderedChartInputHom S D) (fun v => orderedChartPointHom S D (X v))

private theorem orderedChartPolynomialEval_comp_rename (i : OrderedLabel.{u} n) :
    (orderedChartPolynomialEval S D).comp (orderedChartLabelRename S D i).toRingHom =
      orderedChartLabelEval S D i := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [orderedChartPolynomialEval, orderedChartLabelRename, orderedChartLabelEval]
  · intro v
    cases v <;> simp [orderedChartPolynomialEval, orderedChartLabelRename, orderedChartLabelEval]

private theorem orderedChartPolynomialEval_comp_map :
    (orderedChartPolynomialEval S D).comp (MvPolynomial.map (algebraMap S ChartRing)) =
      orderedChartPointHom S D := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, map_C, orderedChartPolynomialEval, eval₂Hom_C]
    change orderedChartInputHom S D (algebraMap S ChartRing a) =
      orderedChartPointHom S D (algebraMap S (OrderedCoordinateRing S n) a)
    have h := orderedChartCoefficient_relation S D
      (algebraMap S (MvPolynomial (CycleIndex.{u} n) S) a)
    simpa only [AlgHom.commutes] using h
  · intro v
    simp [orderedChartPolynomialEval]

theorem orderedChartPolynomialEval_surjective :
    Function.Surjective (orderedChartPolynomialEval S D) := by
  intro t
  induction t using orderedChartRing_induction_on S D with
  | hprod a b =>
    refine ⟨C a * MvPolynomial.map (algebraMap S ChartRing) b, ?_⟩
    rw [map_mul, show orderedChartPolynomialEval S D (C a) = orderedChartInputHom S D a
      from eval₂Hom_C _ _ _, ← RingHom.comp_apply, orderedChartPolynomialEval_comp_map]
  | hadd a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p + q, map_add _ _ _⟩

/-- The reduced ordered chart receives the product of the tautological family rings. -/
def orderedChartTautologicalQuotient (hn : 0 < n) :
    orderedChartLabelledRing S D →+* (TensorChart ⧸ nilradical TensorChart) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (orderedChartPolynomialEval S D)) (by
    change orderedChartLabelledIdeal S D ≤
      RingHom.ker ((Ideal.Quotient.mk _).comp (orderedChartPolynomialEval S D))
    rw [orderedChartLabelledIdeal, iSup_le_iff]
    intro i
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    change Ideal.Quotient.mk _
      (((orderedChartPolynomialEval S D).comp (orderedChartLabelRename S D i).toRingHom) q) = 0
    rw [orderedChartPolynomialEval_comp_rename, Ideal.Quotient.eq_zero_iff_mem]
    exact orderedChartLabelEval_mem_nilradical S D hn i hq)

@[simp]
theorem orderedChartTautologicalQuotient_mk (hn : 0 < n) (p : LabelledPolynomials) :
    orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (orderedChartPolynomialEval S D p) := rfl

/-- Every element of the reduced ordered chart comes from the labelled families. -/
theorem orderedChartTautologicalQuotient_surjective (hn : 0 < n) :
    Function.Surjective (orderedChartTautologicalQuotient S D hn) := by
  intro x
  obtain ⟨p, hp⟩ := (Ideal.Quotient.mk_surjective.comp
    (orderedChartPolynomialEval_surjective S D)) x
  exact ⟨Ideal.Quotient.mk _ p, hp⟩

end QtSelection.Geometry.MonomialChart.Atlas
