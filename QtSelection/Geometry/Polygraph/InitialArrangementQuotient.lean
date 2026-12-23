import QtSelection.Geometry.Polygraph.OutsideOriginalPolynomial

/-!
# The first quotient in the common-basis induction

The distinguished original point has horizontal coordinate zero and is
unused by every added label. The quotient is the polygraph on the other
original labels, with the unused vertical coordinate retained.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

private def quotientOfComapOfSurj {R P A : Type*} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] (q : P →ₐ[R] A) (hq : Function.Surjective q) (I : Ideal A) :
    (P ⧸ (I.comap q.toRingHom)) ≃ₐ[R] (A ⧸ I) := by
  let f := (Ideal.Quotient.mkₐ R I).comp q
  have hker : I.comap q.toRingHom = RingHom.ker f.toRingHom := by
    ext p
    change q p ∈ I ↔ Ideal.Quotient.mk I (q p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  exact (Ideal.quotientEquivAlgOfEq R hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) (Ideal.Quotient.mk_surjective.comp hq))

private theorem quotientOfComapOfSurj_mk {R P A : Type*}
    [CommRing R] [CommRing P] [CommRing A] [Algebra R P] [Algebra R A]
    (q : P →ₐ[R] A) (hq : Function.Surjective q) (I : Ideal A) (p : P) :
    quotientOfComapOfSurj q hq I (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk I (q p) :=
  rfl

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι] [Fintype κ]

local notation "P" => AmbientRing R (Unit ⊕ ι) κ
local notation "A" => CoordinateRing R (Unit ⊕ ι) κ
local notation "o" => (Sum.inl () : Unit ⊕ ι)
local notation "q" => Ideal.Quotient.mk (relations R (Unit ⊕ ι) κ)
local notation "F" => insideAssignmentFamily Unit ι κ

/-- The ideal of the distinguished point with no added labels and horizontal
coordinate zero. -/
def initialArrangementIdeal : Ideal A :=
  arrangementIdeal R (Unit ⊕ ι) κ 1 {o} Finset.univ

local notation "J" => initialArrangementIdeal R ι κ

omit [DecidableEq ι] [Fintype κ] in
theorem mem_insideAssignmentFamily_iff (f : κ → Unit ⊕ ι) :
    f ∈ F ↔ ∀ j, f j ≠ o := by
  constructor
  · rintro ⟨g, rfl⟩ j
    exact Sum.inr_ne_inl
  · intro h
    have hi (j : κ) : ∃ i : ι, Sum.inr i = f j := by
      cases he : f j with
      | inl x => exact (h j (he.trans (congrArg Sum.inl (Subsingleton.elim x ())))).elim
      | inr i => exact ⟨i, rfl⟩
    choose g hg using hi
    exact ⟨g, funext hg⟩

/-- The ambient ideal for the initial arrangement is the horizontal cut of
the actual family of assignments avoiding the distinguished point. -/
theorem initialArrangementIdeal_comap :
    Ideal.comap q J = horizontalCoordinateIdeal R (Unit ⊕ ι) κ F (.inl o) := by
  rw [horizontalCoordinateIdeal_eq_iInf_sectionErase]
  ext p
  change q p ∈ J ↔
    p ∈ ⨅ f : F, RingHom.ker (horizontalSectionErase R (Unit ⊕ ι) κ f.val (.inl o)).toRingHom
  rw [initialArrangementIdeal, mem_arrangementIdeal_iff, Ideal.mem_iInf]
  constructor
  · intro h f
    have hAvoid : ∀ j, f.val j ≠ o := (mem_insideAssignmentFamily_iff ι κ f.val).mp f.property
    have hdis : Disjoint ({o} : Finset (Unit ⊕ ι)) (Finset.univ.image f.val) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have he : i = o := Finset.mem_singleton.mp hi
      obtain ⟨j, _, hje⟩ := Finset.mem_image.mp hj
      exact hAvoid j (hje.trans he)
    let s : ArrangementSection (Unit ⊕ ι) κ 1 {o} Finset.univ :=
      ⟨(f.val, {o}), Finset.Subset.refl _, hdis, by simp⟩
    exact h s
  · intro h s
    have hT : s.val.2 = {o} :=
      Finset.eq_of_subset_of_card_le s.property.1 (by simpa using s.property.2.2)
    have hAvoid (j : κ) : s.val.1 j ≠ o := by
      intro hj
      have hz : s.val.1 j ∈ s.val.2 := by rw [hT, hj]; exact Finset.mem_singleton_self _
      exact (Finset.disjoint_left.mp s.property.2.1 hz) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    let f : F := ⟨s.val.1, (mem_insideAssignmentFamily_iff ι κ _).mpr hAvoid⟩
    change eraseHorizontal R (Unit ⊕ ι) s.val.2 (sectionEval R (Unit ⊕ ι) κ s.val.1 p) = 0
    rw [hT]
    exact h f

private abbrev insideFamilyRing :=
  AssignmentFamilyCoordinateRing R (Unit ⊕ ι) κ F

private abbrev distinguishedHorizontal :=
  assignmentFamilyHorizontalCoordinate R (Unit ⊕ ι) κ F (.inl o)

/-- The first quotient in the induction, expressed as a principal cut of the
family avoiding the distinguished point. -/
def initialArrangementQuotientEquivCut :
    (A ⧸ J) ≃ₐ[R] (insideFamilyRing R ι κ ⧸ Ideal.span {distinguishedHorizontal R ι κ}) := by
  let f := quotientOfComapOfSurj (Ideal.Quotient.mkₐ R (relations R (Unit ⊕ ι) κ))
    Ideal.Quotient.mk_surjective J
  let g := quotientOfComapOfSurj (Ideal.Quotient.mkₐ R (assignmentFamilyRelations R (Unit ⊕ ι) κ F))
    Ideal.Quotient.mk_surjective (Ideal.span {distinguishedHorizontal R ι κ})
  exact f.symm.trans ((Ideal.quotientEquivAlgOfEq R
    ((initialArrangementIdeal_comap R ι κ).trans
      (comap_assignmentFamilyHorizontalPrincipal R (Unit ⊕ ι) κ F (.inl o)).symm)).trans g)

/-- The cut equivalence is induced by the two quotient maps out of the
same ambient polynomial ring. -/
@[simp]
theorem initialArrangementQuotientEquivCut_mk (p : P) :
    initialArrangementQuotientEquivCut R ι κ (Ideal.Quotient.mk J (q p)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p) := by
  let q₁ := Ideal.Quotient.mkₐ R (relations R (Unit ⊕ ι) κ)
  let q₂ := Ideal.Quotient.mkₐ R (assignmentFamilyRelations R (Unit ⊕ ι) κ F)
  let L : Ideal (insideFamilyRing R ι κ) := Ideal.span {distinguishedHorizontal R ι κ}
  let e := quotientOfComapOfSurj q₁ (show Function.Surjective q₁ from
    Ideal.Quotient.mk_surjective) J
  let f := quotientOfComapOfSurj q₂ (show Function.Surjective q₂ from
    Ideal.Quotient.mk_surjective) L
  let h : Ideal.comap q₁.toRingHom J = L.comap q₂.toRingHom :=
    (initialArrangementIdeal_comap R ι κ).trans
      (comap_assignmentFamilyHorizontalPrincipal R (Unit ⊕ ι) κ F (.inl o)).symm
  change f (Ideal.quotientEquivAlgOfEq R h (e.symm (Ideal.Quotient.mk J (q₁ p)))) =
    Ideal.Quotient.mk L (q₂ p)
  have he : e (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk J (q₁ p) :=
    quotientOfComapOfSurj_mk q₁ _ J p
  rw [← he, AlgEquiv.symm_apply_apply, Ideal.quotientEquivAlgOfEq_mk]
  rfl

end QtSelection.Geometry.Polygraph
