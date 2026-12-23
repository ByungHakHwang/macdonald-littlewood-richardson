import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedFlatBaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-!
# Reducedness of a flat family from its generic fibres

A reduced ring injects into the product of its minimal-prime residue
fields. When there are finitely many minimal primes, a flat algebra
injects into the product of its generic fibres.

For schemes, reducedness similarly descends from the generic stalk
fibres or from a reduced restriction over a schematically dense open.
These criteria apply to the raw ordered nested Hilbert pullback.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry

universe u

/-- Reducedness of a flat scheme over a reduced base can be checked over
the generic stalks when the base has finitely many irreducible components. -/
theorem scheme_isReduced_of_flat_of_genericStalkFibres
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsReduced Y] [Finite (irreducibleComponents Y)]
    (h : ∀ Z : irreducibleComponents Y,
      IsReduced (pullback f (Y.fromSpecStalk Z.property.1.genericPoint))) :
    IsReduced X := by
  let pt (Z : irreducibleComponents Y) := Y.presheaf.stalk Z.property.1.genericPoint
  have hField (Z : irreducibleComponents Y) : IsField (pt Z) :=
    isField_stalk_of_closure_mem_irreducibleComponents _ _ (by
      rw [Z.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.property)]
      exact Z.property)
  let (Z : irreducibleComponents Y) := (hField Z).toField
  let T := ∐ fun Z ↦ Spec (pt Z)
  let j : T ⟶ Y := Sigma.desc fun Z ↦ Y.fromSpecStalk Z.property.1.genericPoint
  let : Finite T := (sigmaMk _).finite_iff.mp inferInstance
  let : QuasiCompact j := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  let : IsSchemeTheoreticallyDominant j := by
    rw [isSchemeTheoreticallyDominant_iff_isDominant, isDominant_iff, denseRange_iff_closure_range,
      Set.eq_univ_iff_forall]
    intro y
    let Z : irreducibleComponents Y := ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
    let c : Spec (pt Z) ⟶ T := Sigma.ι (fun Z ↦ Spec (pt Z)) Z
    let z₀ := IsLocalRing.closedPoint (pt Z)
    let z : T := c z₀
    have hc : c ≫ j = Y.fromSpecStalk Z.property.1.genericPoint :=
      Sigma.ι_comp_desc _ _
    have hjz : j z = Z.property.1.genericPoint :=
      (Scheme.Hom.comp_apply c j z₀).symm.trans
        ((congrArg (fun a : Spec (pt Z) ⟶ Y ↦ a z₀) hc).trans
          Scheme.fromSpecStalk_closedPoint)
    have hz : j z ⤳ y := by
      rw [hjz]
      exact (IsIrreducible.isGenericPoint_genericPoint _ isClosed_irreducibleComponent).specializes
        mem_irreducibleComponent
    have hzRange : j z ∈ closure (Set.range j) := subset_closure ⟨z, rfl⟩
    exact hz.mem_closed isClosed_closure hzRange
  suffices IsReduced (pullback f j) from
    IsSchemeTheoreticallyDominant.isReduced (pullback.fst f j)
  have H := IsUniversalColimit.isPullback_of_isColimit_left
    (X := fun Z ↦ Spec (pt Z))
    (FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct _))
    (fun Z ↦ Y.fromSpecStalk Z.property.1.genericPoint) j f _ _
    (fun _ ↦ .of_hasPullback _ _) (coproductIsCoproduct _)
  apply +allowSynthFailures @isReduced_of_isOpenImmersion (f := H.isoPullback.inv)
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := sigmaOpenCover _)
  exact fun Z ↦ h Z

end QtSelection.Geometry

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

section Reducedness

variable (S : Type u) [CommRing S] [Algebra ℚ S] (k : ℕ)

local notation "N" => nestedHilbertScheme S (k + 1) ((k + 1) + 1)
local notation "p" => nestedHilbertFirstProjection S (k + 1) ((k + 1) + 1)
local notation "ρ" => isospectralToHilbert S (Nat.succ_pos k)

/-- The flat ordered pullback is reduced if its fibres over the generic
stalks of the ordinary nested scheme are reduced. -/
theorem orderedNestedFirstRaw_isReduced_of_genericStalkFibres
    [IsReduced (N)] [Flat (ρ)] [Finite (irreducibleComponents N)]
    (h : ∀ Z : irreducibleComponents N,
      IsReduced (pullback (pullback.fst (p) (ρ)) ((N).fromSpecStalk Z.property.1.genericPoint))) :
    IsReduced (pullback (p) (ρ)) :=
  scheme_isReduced_of_flat_of_genericStalkFibres (pullback.fst (p) (ρ)) h

end Reducedness

variable (S : Type u) [Field S] [Algebra ℚ S] (k : ℕ)

/-- If the raw ordered nested pullback is reduced, its defining reduction
map is an isomorphism to that pullback. -/
def orderedNestedFirstReductionIsoRaw [IsReduced (orderedNestedFirstRaw S k)] :
    orderedNestedFirstScheme S k ≅ orderedNestedFirstRaw S k := by
  let : IsIso (schemeReductionι (orderedNestedFirstRaw S k)) :=
    isIso_of_isClosedImmersion_of_surjective _
  exact asIso (schemeReductionι (orderedNestedFirstRaw S k))

@[simp]
theorem orderedNestedFirstReductionIsoRaw_hom [IsReduced (orderedNestedFirstRaw S k)] :
    (orderedNestedFirstReductionIsoRaw S k).hom = schemeReductionι (orderedNestedFirstRaw S k) :=
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
