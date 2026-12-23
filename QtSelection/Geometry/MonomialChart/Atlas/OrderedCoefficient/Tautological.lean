import QtSelection.Geometry.CycleForm.Support
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRing

/-!
# The labelled tautological relations on the reduced ordered chart

At every geometric point of the ordered chart, each label is a point of the
tautological family. Therefore every labelled tautological equation belongs
to the nilradical of the ordered chart ring.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "CoeffChart" => CoordinateRing S (ferrersWords D)
local notation "TensorChart" => orderedChartRing S D

/-- The ideal of the universal embedded family on a Ferrers chart. -/
abbrev orderedChartTautologicalIdeal : Ideal (Plane (R := CoeffChart)) :=
  (homEquivChartIdeal (AlgHom.id S CoeffChart)).val

/-- Evaluate the plane variables at one label over the universal chart. -/
def orderedChartLabelEval (i : OrderedLabel.{u} n) : Plane (R := CoeffChart) →+* TensorChart :=
  eval₂Hom (orderedChartInputHom S D)
    (fun | PlaneVar.x => orderedChartPointHom S D (X (i, false))
         | PlaneVar.y => orderedChartPointHom S D (X (i, true)))

private theorem orderedChartLabelEval_zero_in_field {K : Type u} [Field K] [IsAlgClosed K]
    (hn : 0 < n) (ρ : TensorChart →+* K) (i : OrderedLabel.{u} n) {q : Plane (R := CoeffChart)}
    (hq : q ∈ orderedChartTautologicalIdeal S D) : ρ (orderedChartLabelEval S D i q) = 0 := by
  let r := ρ.comp (orderedChartInputHom S D)
  let o := ρ.comp (orderedChartPointHom S D)
  let : Algebra S K := (r.comp (algebraMap S CoeffChart)).toAlgebra
  let f : CoeffChart →ₐ[S] K := { __ := r, commutes' := fun _ ↦ rfl }
  let g : OrderedCoordinateRing S n →ₐ[S] K := {
    __ := o
    commutes' := fun c ↦ by
      change o (algebraMap S (OrderedCoordinateRing S n) c) = r (algebraMap S CoeffChart c)
      have hc := congrArg ρ (orderedChartCoefficient_relation S D
        (algebraMap S (MvPolynomial (CycleIndex.{u} n) S) c))
      simpa only [AlgHom.commutes, r, o, RingHom.comp_apply] using hc.symm }
  let p : OrderedLabel.{u} n → K × K := fun j ↦ (g (X (j, false)), g (X (j, true)))
  have hp : orderedPointEval S p = g := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, b⟩
    cases b <;> simp [orderedPointEval, p]
  have hRing :
      f.toRingHom.comp (cycleCoefficientHom S n (ferrersWords D)).toRingHom =
        g.toRingHom.comp (orderedCycleCoefficientHom S n).toRingHom := by
    apply RingHom.ext
    intro a
    exact congrArg ρ (orderedChartCoefficient_relation S D a)
  have hGeom :
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D) ≫
          ferrersCycleMap S hn = orderedPointOf S p ≫ orderedCycleMap S n := by
    rw [Category.assoc, ferrersChartInclusion_comp_ferrersCycleMap]
    unfold chartCycleMap orderedPointOf orderedCycleMap
    rw [hp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hRing]
  obtain ⟨j, hj⟩ := ferrersWords_hasOne hn D
  have hMap : (homEquivChartIdeal f).val =
      (orderedChartTautologicalIdeal S D).map (MvPolynomial.map f.toRingHom) := by
    simpa using homEquivChartIdeal_comp f (AlgHom.id S CoeffChart) hj
  have hqK : MvPolynomial.map f.toRingHom q ∈ (homEquivChartIdeal f).val := by
    rw [hMap]
    exact Ideal.mem_map_of_mem _ hq
  have hzero := eval_orderedPoint_eq_zero_of_chartOrderedPoint_compatible S hn D f p hGeom i hqK
  have hEval :
      ρ.comp (orderedChartLabelEval S D i) =
        (MvPolynomial.eval (fun | PlaneVar.x => (p i).1 | PlaneVar.y => (p i).2)).comp
          (MvPolynomial.map f.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, orderedChartLabelEval, eval₂Hom_C, RingHom.comp_apply,
        MvPolynomial.map_C, eval_C]
      rfl
    · intro v
      cases v <;> simp only [RingHom.comp_apply, orderedChartLabelEval, eval₂Hom_X',
        MvPolynomial.map_X, eval_X] <;> rfl
  exact (DFunLike.congr_fun hEval q).trans hzero

/-- Every labelled equation of the tautological family vanishes on the reduced chart. -/
theorem orderedChartLabelEval_mem_nilradical (hn : 0 < n) (i : OrderedLabel.{u} n)
    {q : Plane (R := CoeffChart)} (hq : q ∈ orderedChartTautologicalIdeal S D) :
    orderedChartLabelEval S D i q ∈ nilradical TensorChart := by
  rw [nilradical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro P hP
  let : P.IsPrime := hP
  let F := Ideal.ResidueField (R := TensorChart) P
  let K := AlgebraicClosure F
  let j : F →+* K := algebraMap F K
  have hz := orderedChartLabelEval_zero_in_field S D hn
    (j.comp (algebraMap TensorChart F)) i hq
  rw [← Ideal.ker_algebraMap_residueField (R := TensorChart) P, RingHom.mem_ker]
  apply j.injective
  exact hz.trans (map_zero j).symm

end QtSelection.Geometry.MonomialChart.Atlas
