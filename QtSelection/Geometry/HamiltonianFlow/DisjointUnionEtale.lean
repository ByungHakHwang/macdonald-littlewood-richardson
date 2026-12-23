import QtSelection.Geometry.HamiltonianFlow.DisjointUnionLifting
import QtSelection.Geometry.HamiltonianFlow.EtaleAffineLifting

/-!
# The disjoint-union map of plane Hilbert schemes is étale
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

/-- Forming the union of a disjoint ordered pair of finite plane subschemes
is étale over a Noetherian coefficient ring. -/
theorem etale_globalUnionToFerrers (S : Type u) [CommRing S] [IsNoetherianRing S]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m) :
    Etale (globalUnionToFerrers S hn hm h) := by
  let f := globalUnionToFerrers S hn hm h
  let bY := ferrersToBase S h
  let : LocallyOfFinitePresentation bY := inferInstance
  let : IsLocallyNoetherian (ferrersScheme S h) :=
    LocallyOfFiniteType.isLocallyNoetherian bY
  let : LocallyOfFiniteType (f ≫ bY) := by
    change LocallyOfFiniteType (globalUnionToFerrers S hn hm h ≫ ferrersToBase S h)
    rw [globalUnionToFerrers_over_base]
    infer_instance
  let : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f bY
  apply QtSelection.Geometry.HamiltonianFlow.etale_of_affine_squareZero_lifting
  intro B _ I hI b a hSquare
  let e := (Spec.preimage (b ≫ bY)).hom
  let : Algebra S B := e.toAlgebra
  have hb : b ≫ bY = Spec.algebraMap S B := (Spec.map_preimage (b ≫ bY)).symm
  let g := Ideal.Quotient.mkₐ S I
  have hNil (x : B) (hx : x ∈ RingHom.ker g.toRingHom) : IsNilpotent x := by
    have hx' : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
    refine ⟨2, ?_⟩
    have hSq : x ^ 2 ∈ I ^ 2 := by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hx' hx'
    rwa [hI, Ideal.mem_bot] at hSq
  have ha : a ≫ (disjointPairOpen S hn hm).ι ≫ inputPairToBase S hn hm =
      Spec.algebraMap S (B ⧸ I) := by
    rw [← globalUnionToFerrers_over_base S hn hm h, ← Category.assoc, hSquare,
      Category.assoc, hb, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact existsUnique_lift_globalUnionToFerrers_of_nil_extension hn hm h g
    Ideal.Quotient.mk_surjective hNil b hb a ha hSquare

end QtSelection.Geometry.MonomialChart.Atlas
