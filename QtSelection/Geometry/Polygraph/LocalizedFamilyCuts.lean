import QtSelection.Geometry.Polygraph.AssignmentFamilyCuts
import QtSelection.Geometry.Polygraph.LocalizedGroupedArrangement

/-!
# Localizing a prescribed horizontal cut in a selected family
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [Finite ι] [Finite κ]
variable (S : Type*) [CommRing S] [Algebra (OrderedRing R ι) S]
variable (D : Submonoid (OrderedRing R ι)) [hLocalization : IsLocalization D S]
variable {γ : Type*} [Finite γ] (group : ι → γ)

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "U" => S ⊗[B] A
local notation "u" => familyTensorInclude R ι κ S
local notation "J" => groupedAssignmentIdeal R ι κ S group
local notation "F" g:max => Set.ofPred (fun f : κ → ι ↦ group ∘ f = g)

local instance familyCutTensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing

variable (hSeparated : ∀ ⦃i j : ι⦄, group i ≠ group j →
  IsUnit (algebraMap (OrderedRing R ι) S (X (i, true) - X (j, true))))

private def groupedFamilyIntersectionEquiv (s : Set (κ → ι)) (g : κ → γ) :
    {f : s // group ∘ f.val = g} ≃ (s ∩ F g : Set (κ → ι)) where
  toFun f := ⟨f.val.val, f.val.property, f.property⟩
  invFun f := ⟨⟨f.val, f.property.1⟩, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

include D hLocalization hSeparated in
/-- Restrict the localized ideal of a chosen family to the compatible group alone. -/
theorem map_assignmentFamilyIdeal_groupedQuotient_eq_inter (s : Set (κ → ι)) (g : κ → γ) :
    ((assignmentFamilyIdeal R ι κ s).map u).map (Ideal.Quotient.mk (J g)) =
      ((assignmentFamilyIdeal R ι κ (s ∩ F g)).map u).map (Ideal.Quotient.mk (J g)) := by
  let : Module.Flat B S := IsLocalization.flat S D
  rw [map_assignmentFamilyIdeal_eq_iInf R ι κ S D, map_assignmentFamilyIdeal_eq_iInf R ι κ S D]
  let I (f : s) : Ideal U := RingHom.ker (evaluateSection R ι κ S f.val).toRingHom
  let support (f : s) : κ → γ := group ∘ f.val
  have hI (f : s) : J (support f) ≤ I f :=
    iInf_le (fun z : GroupedAssignments ι κ group (support f) ↦
      RingHom.ker (evaluateSection R ι κ S z.val).toRingHom) ⟨f.val, rfl⟩
  rw [map_iInf_groupedAssignmentQuotient_supported R ι κ S group hSeparated I support hI g,
    map_iInf_groupedAssignmentQuotient R ι κ S group hSeparated]
  let e := groupedFamilyIntersectionEquiv ι κ group s g
  let L (f : (s ∩ F g : Set (κ → ι))) : Ideal (U ⧸ J g) :=
    (RingHom.ker (evaluateSection R ι κ S f.val).toRingHom).map (Ideal.Quotient.mk (J g))
  change (⨅ f : {f : s // group ∘ f.val = g}, L (e f)) = ⨅ f, L f
  exact e.surjective.iInf_comp L

include D hLocalization hSeparated in
/-- An actual special assignment-family cut on a localized grouped component
is the base change of the matching cut of the unlocalized family. -/
theorem map_assignmentFamilyCutIdeal_groupedFamily (s : Set (κ → ι)) (g : κ → γ) (c : ι ⊕ κ) :
    (((assignmentFamilyCutIdeal R ι κ s c).map u).map (Ideal.Quotient.mk (J g))).map
      (groupedAssignmentQuotientEquiv R ι κ S D group g).toRingHom =
    (((assignmentFamilyCutIdeal R ι κ (s ∩ F g) c).map
      (assignmentFamilyQuotientMap R ι κ (F g)).toRingHom)).map (includeGroupedFamily R ι κ S group g) := by
  let e := groupedAssignmentQuotientEquiv R ι κ S D group g
  let p := Ideal.Quotient.mk (J g)
  let i := includeGroupedFamily R ι κ S group g
  let f := (assignmentFamilyQuotientMap R ι κ (F g)).toRingHom
  have hComp : e.toRingHom.comp (p.comp u) = i.comp f := by
    apply RingHom.ext
    intro a
    change e (Ideal.Quotient.mk (J g) ((1 : S) ⊗ₜ[B] a)) =
      (1 : S) ⊗ₜ[B] assignmentFamilyQuotientMap R ι κ (F g) a
    rw [groupedAssignmentQuotientEquiv_mk, baseChangedAssignmentFamilyQuotientMap_tmul]
  simp only [assignmentFamilyCutIdeal, Ideal.map_sup]
  rw [map_assignmentFamilyIdeal_groupedQuotient_eq_inter R ι κ S D group hSeparated]
  have hComp' : (groupedAssignmentQuotientEquiv R ι κ S D group g).toRingHom.comp
      ((Ideal.Quotient.mk (J g)).comp u) = (includeGroupedFamily R ι κ S group g).comp
        (assignmentFamilyQuotientMap R ι κ (F g)).toRingHom := hComp
  simp only [Ideal.map_map, hComp']

end QtSelection.Geometry.Polygraph
