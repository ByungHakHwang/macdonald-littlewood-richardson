import QtSelection.Geometry.Polygraph.ArrangementColon
import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.HorizontalCoordinateRadical

/-!
# The principal ideal in the last common-basis induction
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing R ι κ
local notation "q" => Ideal.Quotient.mk (relations R ι κ)

/-- Haiman's last cut, with no restriction on the added labels. -/
theorem arrangementIdeal_singleton_noAdded (i : ι) :
    arrangementIdeal R ι κ 1 {i} ∅ = Ideal.span {originalHorizontalCoordinate R ι κ i} := by
  let L : Ideal (AmbientRing R ι κ) := horizontalCoordinateIdeal R ι κ Set.univ (.inl i)
  have hMap : L.map q = Ideal.span {originalHorizontalCoordinate R ι κ i} := by
    have hx : q (horizontalVariable R ι κ (.inl i)) = originalHorizontalCoordinate R ι κ i := by
      simp [horizontalVariable, originalHorizontalCoordinate, originalCoordinates]
    simp [L, horizontalCoordinateIdeal, Ideal.map_sup, Ideal.map_span, hx]
  have hL : Ideal.comap q (L.map q) = L := by
    have hker : Ideal.comap q ⊥ = relations R ι κ := Ideal.mk_ker
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, hker]
    exact sup_eq_left.mpr (by simp [L, horizontalCoordinateIdeal])
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  rw [← hMap, hL, show L = _ from
    horizontalCoordinateIdeal_eq_iInf_sectionErase R ι κ Set.univ (.inl i)]
  ext p
  change q p ∈ arrangementIdeal R ι κ 1 {i} ∅ ↔ _
  rw [mem_arrangementIdeal_iff, Ideal.mem_iInf]
  constructor
  · intro h f
    let s : ArrangementSection ι κ 1 {i} ∅ := ⟨(f.val, {i}), by simp⟩
    exact h s
  · intro h s
    have hT : s.val.2 = {i} :=
      Finset.eq_of_subset_of_card_le s.property.1 (by simpa using s.property.2.2)
    change eraseHorizontal R ι s.val.2 (sectionEval R ι κ s.val.1 p) = 0
    rw [hT]
    exact h ⟨s.val.1, Set.mem_univ _⟩

variable [IsDomain R]

omit [DecidableEq ι] in
/-- Every original horizontal coordinate is regular on the whole polygraph. -/
theorem mul_originalHorizontalCoordinate_injective (i : ι) :
    Function.Injective (fun a : A ↦ a * originalHorizontalCoordinate R ι κ i) := by
  intro a b h
  apply toSections_injective R ι κ
  funext f
  have he : restrict R ι κ f (originalHorizontalCoordinate R ι κ i) = X (i, false) :=
    DFunLike.congr_fun (restrict_originalCoordinates R ι κ f) (X (i, false))
  have h' := congrArg (restrict R ι κ f) h
  rw [map_mul, map_mul, he] at h'
  exact mul_right_cancel₀ (X_ne_zero _) h'

local notation "V" => VerticalRing R ι
local notation "principal" => fun i : ι ↦ (Ideal.span {originalHorizontalCoordinate R ι κ i} : Ideal A)

omit [DecidableEq ι] in
/-- Multiplication by the distinguished horizontal coordinate identifies the
polygraph with its principal ideal as a module over the vertical coordinates. -/
def mulOriginalHorizontalEquiv (i : ι) :
    A ≃ₗ[V] ((principal i).restrictScalars V : Submodule V A) := by
  let x := originalHorizontalCoordinate R ι κ i
  let f : A →ₗ[V] ((principal i).restrictScalars V : Submodule V A) :=
    { toFun := fun a ↦ ⟨a * x, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (add_mul a b x)
      map_smul' := fun c a ↦ Subtype.ext (by
        change (c • a) * x = c • (a * x)
        exact smul_mul_assoc c a x) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    exact mul_originalHorizontalCoordinate_injective R ι κ i (congrArg Subtype.val hab)
  · intro a
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (show a.val ∈ principal i from a.property)
    exact ⟨b, Subtype.ext hb⟩

omit [DecidableEq ι] in
@[simp]
theorem mulOriginalHorizontalEquiv_apply (i : ι) (a : A) :
    (mulOriginalHorizontalEquiv R ι κ i a).val = a * originalHorizontalCoordinate R ι κ i :=
  rfl

end QtSelection.Geometry.Polygraph
