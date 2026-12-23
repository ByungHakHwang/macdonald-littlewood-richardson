import QtSelection.Geometry.Character.GraphMatchingChartSpec
import QtSelection.Geometry.Character.TripleChartMatching

/-!
# Affine points of the actual graph quotient
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

set_option maxSynthPendingDepth 4

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {R : Type u} [CommRing R] [Algebra K R]

local notation "A" => TripleChartRing K D E F
local notation "c" => hilbertChartTriple K D E F (TripleChartRing K D E F) hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "I" => graphClosureChartIdeal K D E F (TripleChartRing K D E F) hn hm h

omit [CharZero K] [IsAlgClosed K] in
/-- An affine point of the triple chart that lifts to the global graph
closure annihilates the actual affine graph ideal. -/
theorem graphClosureChartIdeal_le_ker_of_graphPoint (e : A →ₐ[K] R)
    (z : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm h)
    (hz : z ≫ j = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ chartTripleInclusion K D E F hn hm h) :
    I ≤ RingHom.ker e.toRingHom := by
  rw [← hilbertChartTriple_eq_chartTripleInclusion] at hz
  let iso := graphClosureChartSpecIso K D E F (TripleChartRing K D E F) hn hm h
  let l : Spec (CommRingCat.of R) ⟶ pullback c j := pullback.lift _ z hz.symm
  let q : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ I)) := l ≫ iso.inv
  have hq : q ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      Spec.map (CommRingCat.ofHom e.toRingHom) := by
    change (l ≫ iso.inv) ≫ _ = _
    rw [← graphClosureChartSpecIso_hom_fst K D E F (TripleChartRing K D E F) hn hm h]
    change (l ≫ iso.inv) ≫ iso.hom ≫ pullback.fst c j = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  have hRing := congrArg (CommRingCat.Hom.hom ∘ Spec.preimage) hq
  simp only [Function.comp_apply, Spec.preimage_comp, Spec.preimage_map,
    CommRingCat.hom_comp] at hRing
  intro a ha
  apply RingHom.mem_ker.mpr
  change e a = 0
  have hVal := DFunLike.congr_fun hRing a
  change (Spec.preimage q).hom (Ideal.Quotient.mk I a) = e a at hVal
  rw [← hVal, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

end QtSelection.Geometry.Character
