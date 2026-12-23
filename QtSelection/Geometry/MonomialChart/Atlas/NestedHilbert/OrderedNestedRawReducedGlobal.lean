import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedDistinctDensity
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedRawReduced

/-!
# Reducedness of the raw ordered nested pullback

The dense distinct locus contains the generic point of every component.
The shorter isospectral covering has reduced fibres there, so flatness over
the smooth ordinary nested scheme gives reducedness of the pullback.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)

local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "π" => nestedHilbertToBase K (k + 1) ((k + 1) + 1)
local notation "p" => nestedHilbertFirstProjection K (k + 1) ((k + 1) + 1)
local notation "ρ" => isospectralToHilbert K (Nat.succ_pos k)
local notation "U" => nestedHilbertFirstDistinctOpen K (k + 1) ((k + 1) + 1)

private theorem genericPoint_mem_dense_open {X : Scheme.{u}}
    (hFinite : (irreducibleComponents X).Finite) (V : X.Opens) (hV : Dense (V : Set X))
    (C : irreducibleComponents X) : C.property.1.genericPoint ∈ V := by
  let W := (⋃₀ (irreducibleComponents X \ {C.val}))ᶜ
  have hClosure : closure W = C.val :=
    closure_sUnion_irreducibleComponents_sdiff_singleton hFinite C.val C.property
  have hW : IsOpen W := by
    unfold W
    rw [sUnion_eq_biUnion, isOpen_compl_iff]
    exact hFinite.sdiff.isClosed_biUnion fun D hD ↦ isClosed_of_mem_irreducibleComponents D hD.1
  have hNe : W.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, closure_empty] at hClosure
    exact C.property.1.nonempty.ne_empty hClosure.symm
  obtain ⟨x, hx, hxV⟩ := hV.inter_open_nonempty W hW hNe
  have hxC : x ∈ C.val := hClosure ▸ subset_closure hx
  exact ((C.property.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)).specializes
    hxC).mem_open V.2 hxV

/-- The raw ordered nested pullback is reduced when the shorter isospectral
cover is flat. -/
theorem orderedNestedFirstRaw_isReduced_of_smaller_flat [Flat ρ] :
    IsReduced (orderedNestedFirstRaw K k) := by
  let : IsReduced N := isReduced_of_smooth_over_field π
  let : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian π
  let : CompactSpace (hilbertScheme K ((k + 1) + 1)) :=
    (hilbertScheme_isNoetherian K ((k + 1) + 1)).toCompactSpace
  let : IsNoetherian N :=
    { toIsLocallyNoetherian := inferInstance
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
        (nestedHilbertSecondProjection K (k + 1) ((k + 1) + 1)) }
  have hFinite := finite_irreducibleComponents_of_isNoetherian (X := N)
  let : Finite (irreducibleComponents N) := hFinite.to_subtype
  apply orderedNestedFirstRaw_isReduced_of_genericStalkFibres K k
  intro C
  let x := C.property.1.genericPoint
  let R := (N).presheaf.stalk x
  have hField : IsField R := isField_stalk_of_closure_mem_irreducibleComponents _ _ (by
    rw [C.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)]
    exact C.property)
  let : Field R := hField.toField
  let z := (N).fromSpecStalk x
  let c : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hz : z c = x := by
    have he : c = IsLocalRing.closedPoint R := Subsingleton.elim _ _
    change (N).fromSpecStalk x c = x
    rw [he, Scheme.fromSpecStalk_closedPoint]
  have hx : x ∈ U := genericPoint_mem_dense_open hFinite U
    (nestedHilbertFirstDistinctOpen_dense K k) C
  have hDistinct : (z ≫ p) c ∈ distinctHilbertImage K (Nat.succ_pos k) := by
    rw [Scheme.Hom.comp_apply, hz]
    exact hx
  let : IsReduced (pullback ρ (z ≫ p)) :=
    isospectralFieldPullback_isReduced_of_distinctPoint K (Nat.succ_pos k) (z ≫ p) hDistinct
  let e := pullbackSymmetry (pullback.fst p ρ) z ≪≫
    pullbackRightPullbackFstIso p ρ z ≪≫ pullbackSymmetry (z ≫ p) ρ
  exact isReduced_of_isOpenImmersion e.hom

/-- Flatness of the shorter isospectral projection passes to the actual
ordered nested scheme. -/
theorem orderedNestedFirstToNested_flat_of_smaller_flat [Flat ρ] :
    Flat (orderedNestedFirstToNested K k) := by
  let : IsReduced (orderedNestedFirstRaw K k) := orderedNestedFirstRaw_isReduced_of_smaller_flat K k
  exact orderedNestedFirstToNested_flat_of_smaller_flat_of_raw_reduced K k

end QtSelection.Geometry.MonomialChart.Atlas
