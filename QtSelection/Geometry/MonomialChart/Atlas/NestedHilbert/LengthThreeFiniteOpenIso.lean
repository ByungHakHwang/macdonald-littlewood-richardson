import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedFiniteLocus
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedLengthTwoProjection
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedResidualProjective

/-!
# The ordered nested projection on its finite-fibre open

The residual projective fibre has dimension zero over the finite locus.
Surjectivity makes the fibre nonempty, so its residual socle determines a
single scheme-theoretic point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

local notation "g" => orderedNestedFirstToLarge K 1
local notation "U" => orderedNestedLengthThreeFiniteOpen K
local notation "f" => g ∣_ U

private theorem orderedNestedLengthThreeFiniteOpen_fieldFiber_isIso {L : Type u} [Field L]
    (x : Spec (CommRingCat.of L) ⟶ (U : Scheme.{u})) : IsIso (pullback.fst x f) := by
  let a := x ≫ (U).ι
  let j := (IsPullback.of_hasPullback x f).paste_vert (isPullback_morphismRestrict g U)
  let e := j.isoPullback
  let : IsFinite f := inferInstanceAs (IsFinite (g ∣_ properFiniteFiberOpen g))
  let : IsLocallyArtinian (pullback x f) := IsLocallyArtinian.of_locallyQuasiFinite (pullback.fst x f)
  have hDim : topologicalKrullDim (pullback a g : Scheme.{u}) ≤ 0 :=
    (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans_le
      (topologicalKrullDim_zero_of_discreteTopology (pullback x f : Scheme.{u}))
  let b := a ≫ isospectralToBase K (Nat.succ_pos 2)
  let : Algebra K L := affinePointAlgebra (A := CommRingCat.of L) b
  have ha : a ≫ isospectralToBase K (Nat.succ_pos 2) = Spec.algebraMap K L :=
    (affinePointAlgebra_map b).symm
  obtain ⟨G, c, h⟩ := exists_fixedNestedResidualTarget_of_isospectralPoint K 2 a ha
  have hRank : Module.finrank L (residualPointSocle G c) ≤ 1 := by
    by_contra hRank
    have hPos : 0 < Module.finrank L (residualPointSocle G c) := by omega
    rw [orderedNestedFirstFiber_topologicalKrullDim_eq_socle K 1 a G c h hPos] at hDim
    have hNat : Module.finrank L (residualPointSocle G c) - 1 ≤ 0 := by exact_mod_cast hDim
    omega
  let : Surjective g := orderedNestedFirstToLarge_surjective K 1
  let : Surjective (pullback.fst a g) := inferInstance
  let x₀ : Spec (CommRingCat.of L) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L)
  obtain ⟨y, _⟩ := (pullback.fst a g).surjective x₀
  let r := orderedNestedFirstFiberIso_fixedResidual K 1 a G c h
  let : Nonempty (fixedNestedResidualFiber G c) := ⟨r.hom y⟩
  let : IsIso (fixedNestedResidualFiberToBase G c) :=
    fixedNestedResidualFiberToBase_isIso_of_finrank_le_one G c hRank
  have hProjection := orderedNestedFirstFiberIso_fixedResidual_hom_comp_toBase K 1 a G c h
  let : IsIso (pullback.fst a g) := by rw [← hProjection]; infer_instance
  rw [← j.isoPullback_hom_fst]
  infer_instance

/-- The actual length-three ordered nested projection is an isomorphism over
its finite-fibre open. -/
theorem orderedNestedLengthThreeFiniteOpen_isIso : IsIso f := by
  let : IsFinite f := inferInstanceAs (IsFinite (g ∣_ properFiniteFiberOpen g))
  let : Surjective g := orderedNestedFirstToLarge_surjective K 1
  let : Surjective f := MorphismProperty.of_isPullback (isPullback_morphismRestrict g U).flip
    (inferInstance : Surjective g)
  let : IsReduced (U : Scheme.{u}) := isReduced_of_isOpenImmersion (U).ι
  let : IsClosedImmersion f := isClosedImmersion_of_finite_of_fieldFibers f (fun L _ x ↦ by
    let : IsIso (pullback.fst x f) := orderedNestedLengthThreeFiniteOpen_fieldFiber_isIso K x
    infer_instance)
  exact isIso_of_isClosedImmersion_of_surjective _

end QtSelection.Geometry.MonomialChart.Atlas
