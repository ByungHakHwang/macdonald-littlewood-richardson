import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonal
import QtSelection.Geometry.Polygraph.IsospectralVerticalFlatness

/-!
# Depth along the target vertical diagonal
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

local notation "hn" => (Nat.succ_pos (k + 1))
local notation "X" => isospectralHilbertScheme K hn
local notation "U" => orderedIsospectralVerticalOffDiagonalOpen K k

/-- Regular equations through an affine point bound the depth in the
ambient stalk. -/
theorem stalk_depth_ge_of_affineChart_regularList {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    {A : Type u} [CommRing A] [IsNoetherianRing A] (c : Spec (CommRingCat.of A) ⟶ Z)
    [IsOpenImmersion c] (p : PrimeSpectrum A) (xs : List A)
    (hmem : ∀ a ∈ xs, a ∈ p.asIdeal)
    (hreg : IsRegular (Localization.AtPrime p.asIdeal)
      (xs.map (algebraMap A (Localization.AtPrime p.asIdeal)))) :
    (xs.length : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of (Z.presheaf.stalk (c p)) (Z.presheaf.stalk (c p))) := by
  rw [← atPrime_depth_eq_stalk_depth_of_openAffine c p]
  rw [IsLocalRing.depth_eq_of_iso
    (QtSelection.Algebra.localizedAtPrimeSelfLinearEquiv p.asIdeal).toModuleIso]
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  apply le_sSup
  refine ⟨_, hreg, ?_, by simp⟩
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal a).mpr (hmem a ha)

set_option maxHeartbeats 600000 in
/-- The vertical differences on a Ferrers chart cut out the actual
complement of the target open. -/
theorem orderedIsospectralVerticalOffDiagonalOpen_preimage_eq_iSup_basicOpen
    (D : FerrersIndex.{u} ((k + 1) + 1)) :
    (isospectralChartInclusion K hn D) ⁻¹ᵁ U =
      ⨆ i, PrimeSpectrum.basicOpen (orderedChartVerticalDifference K D i) := by
  change (isospectralChartInclusion K hn D) ⁻¹ᵁ ((isospectralToOrderedPoints K hn) ⁻¹ᵁ
    orderedVerticalOffDiagonalOpen K (k + 1)) = _
  rw [← Scheme.Hom.comp_preimage, isospectralChartInclusion_toOrderedPoints, orderedVerticalOffDiagonalOpen_preimage_eq_iSup_basicOpen,
    Spec.preimage_map]
  congr 1
  funext i
  change PrimeSpectrum.basicOpen ((orderedProjectionRingHom K D) (orderedVerticalDifference K (k + 1) i)) =
    PrimeSpectrum.basicOpen (orderedChartVerticalDifference K D i)
  change PrimeSpectrum.basicOpen ((orderedProjectionRingHom K D) (_ - _)) = _
  rw [map_sub]
  rfl

/-- The vertical diagonal in the actual target isospectral scheme has
depth at least one less than its length. -/
theorem orderedIsospectralVerticalDiagonal_stalk_depth_ge [IsAlgClosed K] (x : X) (hx : x ∉ U) :
    ((k + 1 : ℕ) : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of ((X).presheaf.stalk x) ((X).presheaf.stalk x)) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : IsLocallyNoetherian (X) := LocallyOfFiniteType.isLocallyNoetherian (isospectralToBase K hn)
  let V := isospectralFerrersOpenCover K hn
  obtain ⟨D, p, rfl⟩ := V.exists_eq x
  let c := isospectralChartInclusion K hn D
  change c p ∉ U at hx
  change ((k + 1 : ℕ) : ℕ∞) ≤
    IsLocalRing.depth (ModuleCat.of ((X).presheaf.stalk (c p)) ((X).presheaf.stalk (c p)))
  have hNoetherian : IsLocallyNoetherian (Spec (CommRingCat.of (reducedOrderedChartRing K D))) :=
    isLocallyNoetherian_of_isOpenImmersion c
  let : IsNoetherianRing (reducedOrderedChartRing K D) :=
    isLocallyNoetherian_Spec.mp hNoetherian
  have hmem (i : Fin (k + 1)) : orderedChartVerticalDifference K D i ∈ p.asIdeal := by
    by_contra hi
    apply hx
    change p ∈ (isospectralChartInclusion K hn D) ⁻¹ᵁ U
    rw [orderedIsospectralVerticalOffDiagonalOpen_preimage_eq_iSup_basicOpen]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (PrimeSpectrum.mem_basicOpen _ _).mpr hi⟩
  have h := stalk_depth_ge_of_affineChart_regularList (isospectralChartInclusion K hn D)
    p (List.ofFn (orderedChartVerticalDifference K D)) (by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hmem i) (Polygraph.orderedChartVerticalDifference_isRegular_atPrime K (k + 1) D p.asIdeal hmem)
  simpa only [List.length_ofFn] using h

end QtSelection.Geometry.MonomialChart.Atlas
