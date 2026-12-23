import QtSelection.Geometry.Character.GraphClosureEmptyInputChartIdeal
import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersDiagonal

/-!
# The containment ideal of the empty-input graph on the common chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra.TensorProduct

namespace QtSelection.Geometry.Character

open AffineFamily MonomialChart.Atlas MonomialChart.Representable

universe u

set_option maxHeartbeats 1000000

private theorem ker_eq_of_affine_iso_over {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : R →+* T) (e : Spec (CommRingCat.of S) ≅ Spec (CommRingCat.of T))
    (h : e.hom ≫ Spec.map (CommRingCat.ofHom g) = Spec.map (CommRingCat.ofHom f)) :
    RingHom.ker f = RingHom.ker g := by
  have h' : e.inv ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g) := by
    rw [← h, e.inv_hom_id_assoc]
  obtain ⟨u, hu⟩ := Spec.map_surjective e.hom
  obtain ⟨v, hv⟩ := Spec.map_surjective e.inv
  rw [← hu, ← Spec.map_comp] at h
  rw [← hv, ← Spec.map_comp] at h'
  have h₁ : u.hom.comp g = f := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have h₂ : v.hom.comp f = g := congrArg CommRingCat.Hom.hom (Spec.map_injective h')
  ext x
  change f x = 0 ↔ g x = 0
  constructor
  · intro hx
    rw [← h₂, RingHom.comp_apply, hx, map_zero]
  · intro hx
    rw [← h₁, RingHom.comp_apply, hx, map_zero]

/-- An ideal `I` whose quotient represents the pullback of `diag` along `c` is the kernel of `f` if the spectrum
of `f` is the same pullback. -/
private theorem eq_ker_of_isPullback {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal R) {c c' : Spec (CommRingCat.of R) ⟶ Y} {diag : X ⟶ Y} {j : Spec (CommRingCat.of S) ⟶ X}
    (hc : c' = c) (H : IsPullback (Spec.map (CommRingCat.ofHom f)) j c diag)
    (h : ∃ e : pullback c' diag ≅ Spec (CommRingCat.of (R ⧸ I)),
      pullback.fst c' diag = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    I = RingHom.ker f := by
  subst hc
  obtain ⟨e, he⟩ := h
  rw [← Ideal.mk_ker (I := I)]
  refine (ker_eq_of_affine_iso_over f (Ideal.Quotient.mk I) (H.isoPullback ≪≫ e) ?_).symm
  rw [Iso.trans_hom, Category.assoc, ← he, H.isoPullback_hom_fst]

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => PairRing K D D
local notation "c" => chartPairInclusion K D D hn hn
local notation "J" => containmentIdeal (firstPairFamily K D D) (secondPairFamily K D D)

include hn in
/-- The coefficient containment ideal on the common Ferrers chart is the
kernel of tensor multiplication, as witnessed by the actual Hilbert diagonal. -/
theorem emptyInputSameFerrersPair_containmentIdeal_eq_ker :
    (J) = RingHom.ker (lmul' K : R →ₐ[K] A).toRingHom := by
  have hc : familyInputPair (S := K) hn hn (firstPairFamily K D D) (secondPairFamily K D D) = c := by
    apply pullback.hom_ext
    · rw [familyInputPair_fst, firstPairFamily_toFerrers]
    · rw [familyInputPair_snd, secondPairFamily_toFerrers]
  exact eq_ker_of_isPullback («R» := R) (S := A) _ (J) hc
    (emptyInputSameFerrersDiagonalChart_isPullback K D hn)
    (emptyInputFamilyPair_exists_specIso hn (firstPairFamily K D D) (secondPairFamily K D D))

end QtSelection.Geometry.Character
