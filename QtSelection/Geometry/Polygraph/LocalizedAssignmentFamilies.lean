import QtSelection.Geometry.Polygraph.ClusterBaseChange
import QtSelection.Geometry.Polygraph.HorizontalCoordinateRadical
import Mathlib.RingTheory.Localization.Algebra

/-!
# Base change of the ideals of assignment families
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ

/-- The ideal inside the full polygraph that restricts it to an assignment family. -/
def assignmentFamilyIdeal (s : Set (κ → ι)) : Ideal A :=
  ⨅ f : s, RingHom.ker (restrict R ι κ f.val).toRingHom

/-- The quotient map from the full polygraph to its assignment-family subarrangement. -/
def assignmentFamilyQuotientMap (s : Set (κ → ι)) : A →ₐ[R] AssignmentFamilyCoordinateRing R ι κ s :=
  Ideal.Quotient.liftₐ (relations R ι κ) (Ideal.Quotient.mkₐ R (assignmentFamilyRelations R ι κ s)) <| by
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (mem_assignmentFamilyRelations_iff R ι κ s p).mpr fun f ↦ Ideal.mem_iInf.mp hp f.val

@[simp]
theorem assignmentFamilyQuotientMap_mk (s : Set (κ → ι)) (p : AmbientRing R ι κ) :
    assignmentFamilyQuotientMap R ι κ s (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (assignmentFamilyRelations R ι κ s) p := rfl

theorem assignmentFamilyQuotientMap_ker (s : Set (κ → ι)) :
    RingHom.ker (assignmentFamilyQuotientMap R ι κ s).toRingHom = assignmentFamilyIdeal R ι κ s := by
  ext a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change assignmentFamilyQuotientMap R ι κ s (Ideal.Quotient.mk (relations R ι κ) p) = 0 ↔ _
  rw [assignmentFamilyQuotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, mem_assignmentFamilyRelations_iff,
    assignmentFamilyIdeal, Ideal.mem_iInf]
  rfl

theorem assignmentFamilyQuotientMap_surjective (s : Set (κ → ι)) :
    Function.Surjective (assignmentFamilyQuotientMap R ι κ s) := by
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨Ideal.Quotient.mk (relations R ι κ) p, rfl⟩

/-- The corresponding quotient of the full polygraph is its actual assignment-family ring. -/
def quotientAssignmentFamilyIdealEquiv (s : Set (κ → ι)) :
    (A ⧸ assignmentFamilyIdeal R ι κ s) ≃ₐ[R] AssignmentFamilyCoordinateRing R ι κ s :=
  (Ideal.quotientEquivAlgOfEq R (assignmentFamilyQuotientMap_ker R ι κ s).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (assignmentFamilyQuotientMap_surjective R ι κ s))

instance assignmentFamilyOrderedAlgebra (s : Set (κ → ι)) :
    Algebra B (AssignmentFamilyCoordinateRing R ι κ s) :=
  ((assignmentFamilyQuotientMap R ι κ s).comp (originalCoordinates R ι κ)).toRingHom.toAlgebra

/-- The quotient to an assignment family also respects the ordered-coordinate algebra. -/
def assignmentFamilyQuotientMapOverOrdered (s : Set (κ → ι)) :
    A →ₐ[B] AssignmentFamilyCoordinateRing R ι κ s where
  __ := (assignmentFamilyQuotientMap R ι κ s).toRingHom
  commutes' _ := rfl

section BaseChange

set_option quotPrecheck false
set_option hygiene false
local notation "U" => S ⊗[B] A
set_option hygiene true

variable (S : Type*) [CommRing S] [Algebra (OrderedRing R ι) S]

local instance assignmentFamilyBaseChangeCommRing : CommRing U := Algebra.TensorProduct.instCommRing

/-- Include the polygraph coordinate ring into the extension of ordered coefficients. -/
def familyTensorInclude : A →+* U :=
  (Algebra.TensorProduct.includeRight : A →ₐ[B] U).toRingHom

/-- The assignment-family quotient map after arbitrary extension of the ordered-coordinate algebra. -/
def baseChangedAssignmentFamilyQuotientMap (s : Set (κ → ι)) :
    U →ₐ[S] (S ⊗[B] AssignmentFamilyCoordinateRing R ι κ s) :=
  Algebra.TensorProduct.map (AlgHom.id S S) (assignmentFamilyQuotientMapOverOrdered R ι κ s)

@[simp]
theorem baseChangedAssignmentFamilyQuotientMap_tmul (s : Set (κ → ι)) (b : S) (a : A) :
    baseChangedAssignmentFamilyQuotientMap R ι κ S s (b ⊗ₜ[B] a) =
      b ⊗ₜ[B] assignmentFamilyQuotientMap R ι κ s a := rfl

theorem baseChangedAssignmentFamilyQuotientMap_ker (s : Set (κ → ι)) :
    RingHom.ker (baseChangedAssignmentFamilyQuotientMap R ι κ S s).toRingHom =
      (assignmentFamilyIdeal R ι κ s).map (familyTensorInclude R ι κ S) := by
  let g := assignmentFamilyQuotientMapOverOrdered R ι κ s
  have hg : Function.Surjective g := assignmentFamilyQuotientMap_surjective R ι κ s
  have h := Algebra.TensorProduct.lTensor_ker («A» := S) g hg
  change RingHom.ker (baseChangedAssignmentFamilyQuotientMap R ι κ S s).toRingHom =
    (RingHom.ker (assignmentFamilyQuotientMap R ι κ s).toRingHom).map (familyTensorInclude R ι κ S) at h
  rwa [assignmentFamilyQuotientMap_ker] at h

theorem baseChangedAssignmentFamilyQuotientMap_surjective (s : Set (κ → ι)) :
    Function.Surjective (baseChangedAssignmentFamilyQuotientMap R ι κ S s) :=
  Algebra.TensorProduct.map_surjective (AlgHom.id S S) (assignmentFamilyQuotientMapOverOrdered R ι κ s)
    (fun x ↦ ⟨x, rfl⟩) (assignmentFamilyQuotientMap_surjective R ι κ s)

/-- An assignment-family quotient commutes with arbitrary change of ordered-coordinate algebra. -/
def baseChangedAssignmentFamilyQuotientEquiv (s : Set (κ → ι)) :
    (U ⧸ (assignmentFamilyIdeal R ι κ s).map (familyTensorInclude R ι κ S)) ≃ₐ[S]
      (S ⊗[B] AssignmentFamilyCoordinateRing R ι κ s) :=
  (Ideal.quotientEquivAlgOfEq S (baseChangedAssignmentFamilyQuotientMap_ker R ι κ S s).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (baseChangedAssignmentFamilyQuotientMap_surjective R ι κ S s))

end BaseChange

variable [Finite ι] [Finite κ] (S : Type*) [CommRing S] [Algebra (OrderedRing R ι) S]
variable (D : Submonoid (OrderedRing R ι)) [hLocalization : IsLocalization D S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "U" => S ⊗[B] A
local notation "d" => Submonoid.map (algebraMap B A) D

local instance assignmentTensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing
local instance assignmentTensorAlgebra : Algebra A U := Algebra.TensorProduct.rightAlgebra

local notation "u" => familyTensorInclude R ι κ S

omit [Finite ι] [Finite κ] in
theorem map_section_denominators (f : κ → ι) :
    Submonoid.map (restrict R ι κ f).toRingHom d = D := by
  change (D.map (algebraMap B A).toMonoidHom).map (restrict R ι κ f).toRingHom.toMonoidHom = D
  rw [Submonoid.map_map]
  have h : (restrict R ι κ f).toRingHom.toMonoidHom.comp (algebraMap B A).toMonoidHom = MonoidHom.id B := by
    apply MonoidHom.ext
    intro b
    exact DFunLike.congr_fun (restrict_originalCoordinates R ι κ f) b
  rw [h, Submonoid.map_id]

@[simp]
theorem evaluateSection_comp_familyTensorInclude (f : κ → ι) :
    (evaluateSection R ι κ S f).toRingHom.comp u = (algebraMap B S).comp (restrict R ι κ f).toRingHom := by
  apply RingHom.ext
  intro a
  change baseChangeToSections R ι κ S ((1 : S) ⊗ₜ[B] a) f =
    algebraMap B S (restrict R ι κ f a)
  rw [baseChangeToSections_tmul, Algebra.smul_def, mul_one]

include D hLocalization in
private theorem ker_evaluateSection_eq_map (f : κ → ι) :
    RingHom.ker (evaluateSection R ι κ S f).toRingHom =
      (RingHom.ker (restrict R ι κ f).toRingHom).map u := by
  let : IsLocalization d U := IsLocalization.tensorRight S D
  let g := (restrict R ι κ f).toRingHom
  let hd : Submonoid.map g d = D := map_section_denominators R ι κ D f
  have h : d ≤ Submonoid.comap g D :=
    (Submonoid.le_comap_map d).trans (le_of_eq (congrArg (Submonoid.comap g.toMonoidHom) hd))
  have hh : (evaluateSection R ι κ S f).toRingHom = IsLocalization.map S g h := by
    apply IsLocalization.ringHom_ext d
    rw [IsLocalization.map_comp]
    exact evaluateSection_comp_familyTensorInclude R ι κ S f
  rw [hh]
  exact IsLocalization.ker_map S g hd

include D hLocalization in
/-- Extending the actual assignment-family ideal to a localization cuts out
precisely the localized sections within that family. -/
theorem map_assignmentFamilyIdeal_eq_iInf (s : Set (κ → ι)) :
    (assignmentFamilyIdeal R ι κ s).map u =
      ⨅ f : s, RingHom.ker (evaluateSection R ι κ S f.val).toRingHom := by
  classical
  let : Fintype s := Fintype.ofFinite s
  let : IsLocalization d U := IsLocalization.tensorRight S D
  rw [assignmentFamilyIdeal]
  simp only [ker_evaluateSection_eq_map R ι κ S D, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (IsLocalization.mapFrameHom d U) _ _

include D hLocalization in
/-- The grouped component ideal from partial separation is the extension of
the original filtered assignment-family ideal. -/
theorem groupedAssignmentIdeal_eq_map {γ : Type*} (group : ι → γ) (f : κ → γ) :
    groupedAssignmentIdeal R ι κ S group f =
      (assignmentFamilyIdeal R ι κ {g | group ∘ g = f}).map u :=
  (map_assignmentFamilyIdeal_eq_iInf R ι κ S D _).symm

include D hLocalization in
/-- The actual grouped component in a localization is the base change of its
unlocalized assignment-family coordinate ring. -/
def groupedAssignmentQuotientEquiv {γ : Type*} (group : ι → γ) (f : κ → γ) :
    (U ⧸ groupedAssignmentIdeal R ι κ S group f) ≃ₐ[S]
      (S ⊗[B] AssignmentFamilyCoordinateRing R ι κ {g | group ∘ g = f}) :=
  (Ideal.quotientEquivAlgOfEq S (groupedAssignmentIdeal_eq_map R ι κ S D group f)).trans
    (baseChangedAssignmentFamilyQuotientEquiv R ι κ S {g | group ∘ g = f})

include D hLocalization in
@[simp]
theorem groupedAssignmentQuotientEquiv_mk {γ : Type*} (group : ι → γ) (f : κ → γ) (x : U) :
    groupedAssignmentQuotientEquiv R ι κ S D group f (Ideal.Quotient.mk (groupedAssignmentIdeal R ι κ S group f) x) =
      baseChangedAssignmentFamilyQuotientMap R ι κ S {g | group ∘ g = f} x := rfl

end QtSelection.Geometry.Polygraph
