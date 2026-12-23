import QtSelection.Geometry.Polygraph.HorizontalTranslation

/-!
# Haiman's principal horizontal radical ideal lemma

For any family of assignment sections, imposing one horizontal coordinate
is the intersection of the corresponding section ideals with that coordinate
set to zero. Over a reduced coefficient ring these ideals are radical.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "P" => AmbientRing R ι κ
local notation "B" => OrderedRing R ι

/-- The equations of an arbitrary union of assignment sections. -/
def assignmentFamilyRelations (F : Set (κ → ι)) : Ideal P :=
  ⨅ f : F, RingHom.ker (sectionEval R ι κ f.val).toRingHom

theorem mem_assignmentFamilyRelations_iff (F : Set (κ → ι)) (p : P) :
    p ∈ assignmentFamilyRelations R ι κ F ↔
      ∀ f : F, sectionEval R ι κ f.val p = 0 :=
  Ideal.mem_iInf

@[simp]
theorem assignmentFamilyRelations_univ :
    assignmentFamilyRelations R ι κ (Set.univ : Set (κ → ι)) = relations R ι κ := by
  apply Ideal.ext
  intro p
  constructor
  · intro hp
    apply Ideal.mem_iInf.mpr
    intro f
    exact (mem_assignmentFamilyRelations_iff R ι κ Set.univ p).mp hp ⟨f, Set.mem_univ f⟩
  · intro hp
    apply (mem_assignmentFamilyRelations_iff R ι κ Set.univ p).mpr
    intro f
    exact Ideal.mem_iInf.mp hp f.val

/-- The ambient ideal after imposing a chosen horizontal coordinate on the union. -/
def horizontalCoordinateIdeal (F : Set (κ → ι)) (c : ι ⊕ κ) : Ideal P :=
  assignmentFamilyRelations R ι κ F ⊔ Ideal.span {horizontalVariable R ι κ c}

/-- The section restriction with the selected horizontal coordinate set to zero. -/
def horizontalSectionErase [DecidableEq ι] (f : κ → ι) (c : ι ⊕ κ) : P →ₐ[R] B :=
  (eraseHorizontal R ι {sectionHorizontalLabel ι κ f c}).comp (sectionEval R ι κ f)

@[simp]
theorem horizontalSectionErase_horizontalVariable [DecidableEq ι] (f : κ → ι) (c : ι ⊕ κ) :
    horizontalSectionErase R ι κ f c (horizontalVariable R ι κ c) = 0 := by
  simp [horizontalSectionErase]

/-- Cutting the union by a horizontal coordinate cuts its assignment sections scheme-theoretically. -/
theorem horizontalCoordinateIdeal_eq_iInf_sectionErase [DecidableEq ι]
    (F : Set (κ → ι)) (c : ι ⊕ κ) : horizontalCoordinateIdeal R ι κ F c =
      ⨅ f : F, RingHom.ker (horizontalSectionErase R ι κ f.val c).toRingHom := by
  apply le_antisymm
  · unfold horizontalCoordinateIdeal
    apply sup_le
    · intro p hp
      apply Ideal.mem_iInf.mpr
      intro f
      change eraseHorizontal R ι {sectionHorizontalLabel ι κ f.val c}
        (sectionEval R ι κ f.val p) = 0
      rw [(mem_assignmentFamilyRelations_iff R ι κ F p).mp hp f, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem]
      apply Ideal.mem_iInf.mpr
      intro f
      exact horizontalSectionErase_horizontalVariable R ι κ f.val c
  · intro p hp
    let τ := ambientHorizontalTranslation R ι κ c
    let J := horizontalCoordinateIdeal R ι κ F c
    have htranslated : τ p ∈ assignmentFamilyRelations R ι κ F := by
      apply (mem_assignmentFamilyRelations_iff R ι κ F (τ p)).mpr
      intro f
      let i := sectionHorizontalLabel ι κ f.val c
      have he : eraseHorizontal R ι {i} (sectionEval R ι κ f.val p) = 0 := Ideal.mem_iInf.mp hp f
      have hcomp : orderedHorizontalTranslation R ι i
          (eraseHorizontal R ι {i} (sectionEval R ι κ f.val p)) =
          orderedHorizontalTranslation R ι i (sectionEval R ι κ f.val p) :=
        DFunLike.congr_fun (orderedHorizontalTranslation_comp_erase R ι i) _
      change sectionEval R ι κ f.val (ambientHorizontalTranslation R ι κ c p) = 0
      rw [sectionEval_ambientHorizontalTranslation, ← hcomp, he, map_zero]
    have hc : horizontalVariable R ι κ c ∈ J :=
      (le_sup_right : Ideal.span {horizontalVariable R ι κ c} ≤ J) (Ideal.mem_span_singleton_self _)
    have ht : τ p ∈ J := (le_sup_left : assignmentFamilyRelations R ι κ F ≤ J) htranslated
    have he : Ideal.Quotient.mk J (τ p) = Ideal.Quotient.mk J p :=
      DFunLike.congr_fun (quotient_comp_ambientHorizontalTranslation R ι κ c J hc) p
    exact Ideal.Quotient.eq_zero_iff_mem.mp (he.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ht))

/-- The ambient ideal of the horizontal section of the union is radical over a reduced ring. -/
theorem horizontalCoordinateIdeal_isRadical [IsReduced R] (F : Set (κ → ι)) (c : ι ⊕ κ) :
    (horizontalCoordinateIdeal R ι κ F c).IsRadical := by
  classical
  rw [horizontalCoordinateIdeal_eq_iInf_sectionErase]
  intro p hp
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hp
  apply Ideal.mem_iInf.mpr
  intro f
  change horizontalSectionErase R ι κ f.val c p = 0
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact Ideal.mem_iInf.mp hn f

/-- The coordinate ring of the chosen assignment union. -/
abbrev AssignmentFamilyCoordinateRing (F : Set (κ → ι)) := P ⧸ assignmentFamilyRelations R ι κ F

/-- The selected horizontal coordinate in the union's coordinate ring. -/
def assignmentFamilyHorizontalCoordinate (F : Set (κ → ι)) (c : ι ⊕ κ) :
    AssignmentFamilyCoordinateRing R ι κ F :=
  Ideal.Quotient.mk (assignmentFamilyRelations R ι κ F) (horizontalVariable R ι κ c)

theorem comap_assignmentFamilyHorizontalPrincipal (F : Set (κ → ι)) (c : ι ⊕ κ) :
    (Ideal.span {assignmentFamilyHorizontalCoordinate R ι κ F c}).comap
      (Ideal.Quotient.mk (assignmentFamilyRelations R ι κ F)) = horizontalCoordinateIdeal R ι κ F c := by
  let I := assignmentFamilyRelations R ι κ F
  let q := Ideal.Quotient.mk I
  let J := horizontalCoordinateIdeal R ι κ F c
  have hMap : J.map q = Ideal.span {assignmentFamilyHorizontalCoordinate R ι κ F c} := by
    simp [J, horizontalCoordinateIdeal, q, I, Ideal.map_sup, Ideal.map_span,
      assignmentFamilyHorizontalCoordinate]
  change (Ideal.span {assignmentFamilyHorizontalCoordinate R ι κ F c}).comap q = J
  rw [← hMap, Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective]
  have hker : Ideal.comap q ⊥ = I := Ideal.mk_ker
  rw [hker]
  exact sup_eq_left.mpr (le_sup_left : I ≤ J)

/-- Haiman's Lemma 4.6.6 for any union of assignment sections over a reduced coefficient ring. -/
theorem assignmentFamilyHorizontalPrincipal_isRadical [IsReduced R]
    (F : Set (κ → ι)) (c : ι ⊕ κ) :
    (Ideal.span {assignmentFamilyHorizontalCoordinate R ι κ F c}).IsRadical := by
  let q := Ideal.Quotient.mk (assignmentFamilyRelations R ι κ F)
  let L := Ideal.span {assignmentFamilyHorizontalCoordinate R ι κ F c}
  have hcomap : L.comap q = horizontalCoordinateIdeal R ι κ F c :=
    comap_assignmentFamilyHorizontalPrincipal R ι κ F c
  intro a ha
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change q p ∈ L
  have hp : p ^ n ∈ L.comap q := by
    change q (p ^ n) ∈ L
    rw [map_pow]
    exact hn
  have hrad : (L.comap q).IsRadical := hcomap.symm ▸ horizontalCoordinateIdeal_isRadical R ι κ F c
  exact hrad (Ideal.mem_radical_iff.mpr ⟨n, hp⟩)

/-- The corresponding assertion in the actual polygraph coordinate ring. -/
theorem coordinateRingHorizontalPrincipal_isRadical [IsReduced R] (c : ι ⊕ κ) :
    (Ideal.span {Ideal.Quotient.mk (relations R ι κ) (horizontalVariable R ι κ c)}).IsRadical := by
  have transfer {I J : Ideal P} (h : I = J) :
      (Ideal.span {Ideal.Quotient.mk I (horizontalVariable R ι κ c)}).IsRadical →
        (Ideal.span {Ideal.Quotient.mk J (horizontalVariable R ι κ c)}).IsRadical := by
    subst J
    exact id
  exact transfer (assignmentFamilyRelations_univ R ι κ)
    (assignmentFamilyHorizontalPrincipal_isRadical R ι κ Set.univ c)

end QtSelection.Geometry.Polygraph
