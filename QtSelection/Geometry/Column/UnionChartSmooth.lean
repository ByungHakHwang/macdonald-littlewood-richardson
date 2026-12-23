import QtSelection.Geometry.Column.UnionChartIsomorphism
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothTangentIsotropy

/-!
# Smoothness of the actual curvilinear union graph chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Params" => CurvilinearUnionRing K n m
local notation "U" => curvilinearTripleToAmbient K hn hm h
local notation "a" => curvilinearUnionParameterImmersion K hn hm h
local notation "G" => globalUnionGraphMap K hn hm h

/-- Restriction of the actual structural map to the three column charts. -/
abbrev curvilinearGraphRestrictionToBase : CurvilinearGraphRestriction K hn hm h ⟶ Spec (CommRingCat.of K) :=
  pullback.snd U (G).imageι ≫ globalUnionGraphClosureToBase K hn hm h

/-- The curvilinear chart of the actual union graph is smooth over the ground field. -/
theorem curvilinearGraphRestriction_smooth : Smooth (curvilinearGraphRestrictionToBase K hn hm h) := by
  obtain ⟨e, he⟩ := exists_curvilinearGraphRestrictionIso K hn hm h
  have hParam : (a ≫ U) ≫ pullback.snd _ _ ≫ ferrersToBase K h = Spec.algebraMap K Params := by
    rw [curvilinearUnionParameterImmersion_toAmbient, familyTriplePoint_snd_assoc,
      familyToFerrers_over_base]
  have hBase : e.hom ≫ curvilinearGraphRestrictionToBase K hn hm h = Spec.algebraMap K Params := by
    change e.hom ≫ pullback.snd U (G).imageι ≫ (G).imageι ≫ pullback.snd _ _ ≫ ferrersToBase K h = _
    rw [← pullback.condition_assoc, ← Category.assoc e.hom (pullback.fst U (G).imageι), he]
    simpa only [Category.assoc] using hParam
  have hSmooth : Smooth (Spec.algebraMap K Params) := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
    exact RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth K Params)
  let hSmooth' : Smooth (e.hom ≫ curvilinearGraphRestrictionToBase K hn hm h) := hBase ▸ hSmooth
  have hh : Smooth (e.inv ≫ e.hom ≫ curvilinearGraphRestrictionToBase K hn hm h) := inferInstance
  simpa only [Iso.inv_hom_id_assoc] using hh

end QtSelection.Geometry.Column
