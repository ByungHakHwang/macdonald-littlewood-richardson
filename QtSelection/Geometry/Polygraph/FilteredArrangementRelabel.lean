import QtSelection.Geometry.Polygraph.LocalizedCoordinateCuts
import QtSelection.Geometry.Polygraph.OriginalTypeRelabel

/-!
# Relabelling and quotienting a filtered arrangement
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing R ι κ

theorem familyIdeal_le_filteredArrangementIdeal (m : ℕ) (original : Finset ι) (added : Finset κ)
    (F : Set (κ → ι)) : assignmentFamilyIdeal R ι κ F ≤ filteredArrangementIdeal R ι κ m original added F := by
  apply le_iInf
  intro c
  have hf : assignmentFamilyIdeal R ι κ F ≤ RingHom.ker (restrict R ι κ c.val.val.1).toRingHom :=
    iInf_le (fun f : F ↦ RingHom.ker (restrict R ι κ f.val).toRingHom) ⟨c.val.val.1, c.property⟩
  intro a ha
  change eraseHorizontal R ι c.val.val.2 (restrict R ι κ c.val.val.1 a) = 0
  rw [show restrict R ι κ c.val.val.1 a = 0 from hf ha, map_zero]

/-- A filtered cut is reduced exactly when its restriction to the chosen
assignment-family quotient is reduced. -/
theorem filteredArrangement_sup_single_isRadical_iff_quotient (m : ℕ) (original : Finset ι)
    (added : Finset κ) (F : Set (κ → ι)) (a : A) :
    (filteredArrangementIdeal R ι κ m original added F ⊔ Ideal.span {a}).IsRadical ↔
      (((filteredArrangementIdeal R ι κ m original added F).map (assignmentFamilyQuotientMap R ι κ F).toRingHom) ⊔
        Ideal.span {assignmentFamilyQuotientMap R ι κ F a}).IsRadical := by
  let I := filteredArrangementIdeal R ι κ m original added F ⊔ Ideal.span {a}
  let q := (assignmentFamilyQuotientMap R ι κ F).toRingHom
  have hq : Function.Surjective q := assignmentFamilyQuotientMap_surjective R ι κ F
  have hKer : RingHom.ker q ≤ I := by
    rw [show RingHom.ker q = assignmentFamilyIdeal R ι κ F from assignmentFamilyQuotientMap_ker R ι κ F]
    exact (familyIdeal_le_filteredArrangementIdeal R ι κ m original added F).trans le_sup_left
  have hm : I.map q = ((filteredArrangementIdeal R ι κ m original added F).map q) ⊔
      Ideal.span {assignmentFamilyQuotientMap R ι κ F a} := by
    change (filteredArrangementIdeal R ι κ m original added F ⊔ Ideal.span {a}).map q = _
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    rfl
  rw [← hm]
  constructor
  · intro h
    have he := congrArg (Ideal.map q) h.radical
    rw [Ideal.map_radical_of_surjective hq hKer] at he
    exact fun _ hz ↦ he ▸ hz
  · intro h
    have hh := h.comap q
    rw [Ideal.comap_map_of_surjective q hq, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hKer] at hh
    exact hh

variable {ι' κ' : Type*} [DecidableEq ι']

/-- Relabelling the sections carries a filtered arrangement to the corresponding
filtered arrangement with all its coordinate constraints transported. -/
theorem map_filteredArrangementIdeal_polygraphRelabelEquiv (e : ι ≃ ι') (d : κ ≃ κ')
    (m : ℕ) (original : Finset ι) (added : Finset κ) (F : Set (κ → ι)) (F' : Set (κ' → ι'))
    (hF : ∀ f : κ → ι, f ∈ F ↔ e ∘ f ∘ d.symm ∈ F') :
    (filteredArrangementIdeal R ι κ m original added F).map (polygraphRelabelEquiv R κ e d).toRingHom =
      filteredArrangementIdeal R ι' κ' m (original.map e.toEmbedding) (added.map d.toEmbedding) F' := by
  let E := polygraphRelabelEquiv R κ e d
  ext a
  obtain ⟨p, rfl⟩ := E.surjective a
  have hm : E p ∈ (filteredArrangementIdeal R ι κ m original added F).map E.toRingHom ↔
      p ∈ filteredArrangementIdeal R ι κ m original added F :=
    Ideal.apply_mem_of_equiv_iff (f := E.toRingEquiv)
  change E p ∈ (filteredArrangementIdeal R ι κ m original added F).map E.toRingHom ↔ _
  rw [hm, filteredArrangementIdeal, filteredArrangementIdeal, Ideal.mem_iInf, Ideal.mem_iInf]
  constructor
  · intro h t
    obtain ⟨s, hs⟩ := arrangementSectionRelabel_isSurjective κ e d t.val
    have ht : e ∘ s.val.1 ∘ d.symm ∈ F' := by
      change (arrangementSectionRelabel κ e d s).val.1 ∈ F'
      rw [hs]
      exact t.property
    have hz : arrangementSectionEval R ι κ s p = 0 := h ⟨s, (hF s.val.1).mpr ht⟩
    change arrangementSectionEval R ι' κ' t.val (polygraphRelabelEquiv R κ e d p) = 0
    rw [← hs, arrangementSectionEval_relabel, hz, map_zero]
  · intro h s
    have ht : (arrangementSectionRelabel κ e d s.val).val.1 ∈ F' := (hF s.val.val.1).mp s.property
    have hz : arrangementSectionEval R ι' κ' (arrangementSectionRelabel κ e d s.val)
        (polygraphRelabelEquiv R κ e d p) = 0 := h ⟨_, ht⟩
    rw [arrangementSectionEval_relabel] at hz
    exact (originalOrderedRelabelEquiv R e).injective (hz.trans ((originalOrderedRelabelEquiv R e).map_zero).symm)

end QtSelection.Geometry.Polygraph
