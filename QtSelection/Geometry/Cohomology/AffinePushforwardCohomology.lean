import QtSelection.Geometry.Canonical.AffineCoherentPushforward
import QtSelection.Geometry.Cohomology.AffineOrderedCechComparison
import QtSelection.Geometry.Cohomology.CechIntersections

/-!
# Cohomology of the direct image along an affine morphism
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.CategoryTheory.CechComplex Stacks.Cohomology.Basis

namespace QtSelection.Geometry.Cohomology

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "P" => Functor.obj (Scheme.Modules.pushforward f) M
set_option hygiene true

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]
  (M : Y.Modules) [M.IsQuasicoherent]

/-- The cohomology of the actual affine direct image agrees with that of
its source. Both complexes use the same tuples of an affine cover with
affine intersections. -/
def affinePushforwardCohomologyIsoOfCover {ι : Type u} [Finite ι] [LinearOrder ι]
    (U : ι → X.Opens) (hU : (⨆ i, U i) = ⊤)
    (hInter : ∀ (n : ℕ) (x : Fin (n + 1) → ι), IsAffineOpen (inter U x)) (m : ℕ) :
    Hgroup X.ringCatSheaf ⊤ m P ≅ Hgroup Y.ringCatSheaf ⊤ m M := by
  let V := (Opens.map f.base).obj ∘ U
  have hV : (⨆ i, V i) = ⊤ := by
    apply SetLike.coe_injective
    simp only [Opens.coe_iSup, Opens.coe_top, V, Function.comp_apply, Opens.map_coe]
    rw [← Set.preimage_iUnion, ← Opens.coe_iSup, hU, Opens.coe_top, Set.preimage_univ]
  have hInterV (n : ℕ) (x : Fin (n + 1) → ι) : IsAffineOpen (inter V x) := by
    rw [inter_preimage_eq f.base U x]
    exact (hInter n x).preimage f
  let : (P).IsQuasicoherent := Canonical.isQuasicoherent_affinePushforward f M
  let e₁ := CechSupport.addCommCoverCohomologyIso U (P).presheaf m ≪≫
    orderedCechHgroupIso P U (fun n i ↦ hInter n i.val) m ≪≫
      eqToIso (congrArg (fun W ↦ Hgroup X.ringCatSheaf W m P) hU)
  let e₂ := CechSupport.addCommCoverCohomologyIso V M.presheaf m ≪≫
    orderedCechHgroupIso M V (fun n i ↦ hInterV n i.val) m ≪≫
      eqToIso (congrArg (fun W ↦ Hgroup Y.ringCatSheaf W m M) hV)
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) m
  let c := cechPreimageIso f.base U M.presheaf
  exact e₁.symm ≪≫ H.mapIso c ≪≫ e₂

/-- A quasi-compact separated target supplies the ordered affine cover
needed for the computation. -/
def affinePushforwardCohomologyIso [CompactSpace X] [X.IsSeparated] (m : ℕ) :
    Hgroup X.ringCatSheaf ⊤ m P ≅ Hgroup Y.ringCatSheaf ⊤ m M := by
  let C := X.affineCover.finiteSubcover
  letI : Fintype C.I₀ := Fintype.ofFinite C.I₀
  let e : ULift.{u} (Fin (Fintype.card C.I₀)) ≃ C.I₀ :=
    Equiv.ulift.trans (Fintype.equivFin C.I₀).symm
  let U := fun i ↦ (C.f (e i)).opensRange
  have hU : (⨆ i, U i) = ⊤ := by
    change (⨆ i, (C.f (e i)).opensRange) = ⊤
    exact (e.surjective.iSup_comp (fun i ↦ (C.f i).opensRange)).trans C.iSup_opensRange
  refine affinePushforwardCohomologyIsoOfCover f M U hU ?_ m
  intro n x
  rw [inter_eq_iInf]
  exact IsAffineOpen.iInf fun j ↦ isAffineOpen_opensRange (C.f (e (x j)))

end QtSelection.Geometry.Cohomology
