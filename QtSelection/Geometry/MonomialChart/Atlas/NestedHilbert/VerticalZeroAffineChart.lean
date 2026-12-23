import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZero
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Local equations of the ordered nested vertical-zero locus
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
variable {A : Type u} [CommRing A]
variable (c : Spec (CommRingCat.of A) ⟶ orderedNestedFirstScheme K k)

local notation "ord" => orderedNestedFirstFullOrder K k
local notation "axis" => orderedAxisInclusion K (n := k + 2) true
local notation "z" => orderedNestedVerticalZeroInclusion K k
local notation "R" => OrderedCoordinateRing K (k + 2)

/-- The vertical coordinates in their label order on an affine chart of the
actual ordered nested scheme. -/
abbrev orderedNestedChartVerticalEquation (j : Fin (k + 2)) : A :=
  (Spec.preimage (c ≫ ord)).hom (MvPolynomial.X (ULift.up j, true))

/-- The vertical ideal on an affine chart of the actual ordered nested scheme. -/
def orderedNestedChartVerticalIdeal : Ideal A :=
  (orderedAxisIdeal (n := k + 2) K true).map (Spec.preimage (c ≫ ord)).hom

local notation "J" => orderedNestedChartVerticalIdeal K k c

theorem orderedNestedChartVerticalIdeal_eq_ofList :
    J = Ideal.ofList (List.ofFn (orderedNestedChartVerticalEquation K k c)) := by
  unfold orderedNestedChartVerticalIdeal orderedAxisIdeal Ideal.ofList
  rw [Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  change x ∈ (Spec.preimage (c ≫ ord)).hom '' Set.range _ ↔
    x ∈ List.ofFn (orderedNestedChartVerticalEquation K k c)
  rw [← Set.range_comp', List.mem_ofFn' (orderedNestedChartVerticalEquation K k c)]
  constructor
  · rintro ⟨⟨j⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨ULift.up j, rfl⟩

/-- The inverse image of the actual axis-zero locus on an affine chart is
the spectrum of the quotient by the ordered vertical equations. -/
def orderedNestedChartVerticalZeroSpecIso :
    pullback c z ≅ Spec (CommRingCat.of (A ⧸ J)) := by
  let I := orderedAxisIdeal (n := k + 2) K true
  let f := (Spec.preimage (c ≫ ord)).hom
  let : Algebra R A := f.toAlgebra
  have hv : c ≫ ord = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    (Spec.map_preimage _).symm
  have hI : (RingHom.ker (algebraMap R (R ⧸ I))).map (algebraMap R A) = J := by
    change (RingHom.ker (Ideal.Quotient.mk I)).map f = I.map f
    rw [Ideal.mk_ker]
  let e : (A ⧸ J) ≃+*
      (A ⧸ (RingHom.ker (algebraMap R (R ⧸ I))).map (algebraMap R A)) :=
    (Ideal.quotientEquivAlgOfEq A hI.symm).toRingEquiv
  exact pullbackRightPullbackFstIso ord axis c ≪≫ pullback.congrHom hv rfl ≪≫
    Punctual.affineMatchingPullbackIso (A := A) Ideal.Quotient.mk_surjective ≪≫
    Scheme.Spec.mapIso e.toCommRingCatIso.op

/-- Every affine open inherits the global upper dimension bound for the
vertical-coordinate quotient. -/
theorem orderedNestedChartVerticalIdeal_quotient_dim_le [IsOpenImmersion c]
    (h : topologicalKrullDim (orderedNestedVerticalZero K k) ≤ ((k + 2 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (A ⧸ J) ≤ ((k + 2 : ℕ) : WithBot ℕ∞) := by
  let e := orderedNestedChartVerticalZeroSpecIso K k c
  have he := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  have hOpen := (pullback.snd c z).isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  change topologicalKrullDim (pullback c z : Scheme.{u}) ≤
    topologicalKrullDim (orderedNestedVerticalZero K k) at hOpen
  rw [he] at hOpen
  change topologicalKrullDim (PrimeSpectrum (A ⧸ J)) ≤ _ at hOpen
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hOpen
  exact hOpen.trans h

end QtSelection.Geometry.MonomialChart.Atlas
