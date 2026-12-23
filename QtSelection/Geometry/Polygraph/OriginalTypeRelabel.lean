import QtSelection.Geometry.Polygraph.AddedTypeRelabel
import QtSelection.Geometry.Polygraph.Arrangements

/-!
# Changing the type of the original labels of a polygraph

A bijection of original labels changes the variables in the ordered and
ambient polynomial rings and also transports every assignment section.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (κ : Type*) {ι ι' : Type*}

/-- Rename both variables of every original point in the ordered polynomial ring. -/
def originalOrderedRelabelEquiv (e : ι ≃ ι') : OrderedRing R ι ≃ₐ[R] OrderedRing R ι' :=
  renameEquiv R (e.prodCongr (Equiv.refl Bool))

/-- Rename the original variables of the ambient ring and keep the additional variables. -/
def originalAmbientRelabelEquiv (e : ι ≃ ι') : AmbientRing R ι κ ≃ₐ[R] AmbientRing R ι' κ :=
  renameEquiv R ((e.prodCongr (Equiv.refl Bool)).sumCongr (Equiv.refl (κ × Bool)))

@[simp]
theorem originalOrderedRelabelEquiv_X (e : ι ≃ ι') (i : ι) (b : Bool) :
    originalOrderedRelabelEquiv R e (X (i, b)) = X (e i, b) := by
  simp [originalOrderedRelabelEquiv]

@[simp]
theorem originalAmbientRelabelEquiv_X_original (e : ι ≃ ι') (i : ι) (b : Bool) :
    originalAmbientRelabelEquiv R κ e (X (.inl (i, b))) = X (.inl (e i, b)) := by
  simp [originalAmbientRelabelEquiv]

@[simp]
theorem originalAmbientRelabelEquiv_X_additional (e : ι ≃ ι') (v : κ × Bool) :
    originalAmbientRelabelEquiv R κ e (X (.inr v)) = X (.inr v) := by
  simp [originalAmbientRelabelEquiv]

theorem sectionEval_originalAmbientRelabel (e : ι ≃ ι') (f : κ → ι) :
    (sectionEval R ι' κ (e ∘ f)).comp (originalAmbientRelabelEquiv R κ e).toAlgHom =
      (originalOrderedRelabelEquiv R e).toAlgHom.comp (sectionEval R ι κ f) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i, b⟩ | ⟨j, b⟩) <;> simp

private theorem relations_originalAmbientRelabel (e : ι ≃ ι') :
    relations R ι' κ = (relations R ι κ).map
      (originalAmbientRelabelEquiv R κ e : AmbientRing R ι κ →+* AmbientRing R ι' κ) := by
  let E := originalAmbientRelabelEquiv R κ e
  ext p
  obtain ⟨q, rfl⟩ := E.surjective p
  have hm : E q ∈ (relations R ι κ).map (E : AmbientRing R ι κ →+* AmbientRing R ι' κ) ↔
      q ∈ relations R ι κ := Ideal.apply_mem_of_equiv_iff (f := E.toRingEquiv)
  change E q ∈ relations R ι' κ ↔ E q ∈ (relations R ι κ).map (E : AmbientRing R ι κ →+* AmbientRing R ι' κ)
  rw [hm]
  constructor
  · intro h
    apply Ideal.mem_iInf.mpr
    intro f
    apply (originalOrderedRelabelEquiv R e).injective
    rw [map_zero]
    exact (DFunLike.congr_fun (sectionEval_originalAmbientRelabel R κ e f) q).symm.trans
      (Ideal.mem_iInf.mp h (e ∘ f))
  · intro h
    apply Ideal.mem_iInf.mpr
    intro f
    let g := e.symm ∘ f
    have hg : e ∘ g = f := funext fun i ↦ e.apply_symm_apply (f i)
    change sectionEval R ι' κ f (E q) = 0
    rw [← hg]
    have he := DFunLike.congr_fun (sectionEval_originalAmbientRelabel R κ e g) q
    change sectionEval R ι' κ (e ∘ g) (E q) =
      originalOrderedRelabelEquiv R e (sectionEval R ι κ g q) at he
    rw [he, show sectionEval R ι κ g q = 0 from Ideal.mem_iInf.mp h g, map_zero]

/-- A bijection of original labels gives an isomorphism of actual polygraph coordinate rings. -/
def originalRelabelEquiv (e : ι ≃ ι') : CoordinateRing R ι κ ≃ₐ[R] CoordinateRing R ι' κ :=
  Ideal.quotientEquivAlg _ _ (originalAmbientRelabelEquiv R κ e)
    (relations_originalAmbientRelabel R κ e)

@[simp]
theorem originalRelabelEquiv_mk (e : ι ≃ ι') (p : AmbientRing R ι κ) :
    originalRelabelEquiv R κ e (Ideal.Quotient.mk (relations R ι κ) p) =
      Ideal.Quotient.mk (relations R ι' κ) (originalAmbientRelabelEquiv R κ e p) :=
  Ideal.quotientEquivAlg_mk _ _ (relations_originalAmbientRelabel R κ e) p

@[simp]
theorem originalRelabelEquiv_mk_X_original (e : ι ≃ ι') (i : ι) (b : Bool) :
    originalRelabelEquiv R κ e (Ideal.Quotient.mk (relations R ι κ) (X (.inl (i, b)))) =
      Ideal.Quotient.mk (relations R ι' κ) (X (.inl (e i, b))) := by
  simp

@[simp]
theorem originalRelabelEquiv_mk_X_additional (e : ι ≃ ι') (v : κ × Bool) :
    originalRelabelEquiv R κ e (Ideal.Quotient.mk (relations R ι κ) (X (.inr v))) =
      Ideal.Quotient.mk (relations R ι' κ) (X (.inr v)) := by
  simp

@[simp]
theorem originalRelabelEquiv_additionalCoordinate (e : ι ≃ ι') (v : κ × Bool) :
    originalRelabelEquiv R κ e (additionalCoordinate R ι κ v) = additionalCoordinate R ι' κ v :=
  originalRelabelEquiv_mk_X_additional R κ e v

@[simp]
theorem restrict_originalRelabelEquiv (e : ι ≃ ι') (f : κ → ι) (a : CoordinateRing R ι κ) :
    restrict R ι' κ (e ∘ f) (originalRelabelEquiv R κ e a) =
      originalOrderedRelabelEquiv R e (restrict R ι κ f a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [originalRelabelEquiv_mk, restrict_mk, restrict_mk]
  exact DFunLike.congr_fun (sectionEval_originalAmbientRelabel R κ e f) p

@[simp]
theorem originalRelabelEquiv_originalCoordinates (e : ι ≃ ι') (p : OrderedRing R ι) :
    originalRelabelEquiv R κ e (originalCoordinates R ι κ p) =
      originalCoordinates R ι' κ (originalOrderedRelabelEquiv R e p) := by
  have h : (originalRelabelEquiv R κ e).toAlgHom.comp (originalCoordinates R ι κ) =
      (originalCoordinates R ι' κ).comp (originalOrderedRelabelEquiv R e).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    simp [originalCoordinates]
  exact DFunLike.congr_fun h p

@[simp]
theorem originalRelabelEquiv_symm (e : ι ≃ ι') :
    (originalRelabelEquiv R κ e).symm = originalRelabelEquiv R κ e.symm := by
  apply AlgEquiv.ext
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  apply (originalRelabelEquiv R κ e).injective
  rw [AlgEquiv.apply_symm_apply, originalRelabelEquiv_mk, originalRelabelEquiv_mk]
  exact congrArg (Ideal.Quotient.mk (relations R ι' κ))
    ((originalAmbientRelabelEquiv R κ e).apply_symm_apply p).symm

section Arrangement

variable {κ' : Type*} [DecidableEq ι] [DecidableEq ι']

/-- Relabelling commutes with imposing vanishing of a selected set of horizontal coordinates. -/
theorem eraseHorizontal_originalOrderedRelabel (e : ι ≃ ι') (T : Finset ι) :
    (eraseHorizontal R ι' (T.map e.toEmbedding)).comp (originalOrderedRelabelEquiv R e).toAlgHom =
      (originalOrderedRelabelEquiv R e).toAlgHom.comp (eraseHorizontal R ι T) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b with
  | false =>
    by_cases hi : i ∈ T <;> simp [hi]
  | true => simp

/-- Simultaneously transport the two label types of a polygraph. -/
def polygraphRelabelEquiv (e : ι ≃ ι') (d : κ ≃ κ') :
    CoordinateRing R ι κ ≃ₐ[R] CoordinateRing R ι' κ' :=
  (originalRelabelEquiv R κ e).trans (addedRelabelEquiv R ι' d)

private theorem image_relabel (e : ι ≃ ι') (d : κ ≃ κ') (f : κ → ι) (added : Finset κ) :
    (added.map d.toEmbedding).image (e ∘ f ∘ d.symm) = (added.image f).map e.toEmbedding := by
  ext j
  simp only [Finset.mem_image, Finset.mem_map_equiv, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨d.symm i, hi, e.injective (he.trans (e.apply_symm_apply j).symm)⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨d i, by simpa using hi, by simp [he]⟩

/-- Transport the labels of a coordinate subspace occurring in an arrangement. -/
def arrangementSectionRelabel (e : ι ≃ ι') (d : κ ≃ κ') {m : ℕ}
    {original : Finset ι} {added : Finset κ} (s : ArrangementSection ι κ m original added) :
    ArrangementSection ι' κ' m (original.map e.toEmbedding) (added.map d.toEmbedding) :=
  ⟨(e ∘ s.val.1 ∘ d.symm, s.val.2.map e.toEmbedding),
    Finset.map_subset_map.mpr s.property.1,
    by rw [image_relabel]; exact (Finset.disjoint_map _).mpr s.property.2.1,
    by simpa using s.property.2.2⟩

/-- Every relabelled allowed coordinate subspace comes from an original one. -/
theorem arrangementSectionRelabel_isSurjective (e : ι ≃ ι') (d : κ ≃ κ') {m : ℕ}
    {original : Finset ι} {added : Finset κ} :
    Function.Surjective (arrangementSectionRelabel κ e d (m := m) (original := original) (added := added)) := by
  intro t
  let T := t.val.2.map e.symm.toEmbedding
  let f := e.symm ∘ t.val.1 ∘ d
  have hT : T.map e.toEmbedding = t.val.2 := by
    ext j
    simp [T, Finset.mem_map_equiv]
  have hf : e ∘ f ∘ d.symm = t.val.1 := by
    funext j
    simp [f]
  have hsubset : T ⊆ original :=
    Finset.map_subset_map.mp (hT.symm ▸ t.property.1)
  have hdisjoint : Disjoint T (added.image f) := by
    apply (Finset.disjoint_map e.toEmbedding).mp
    rw [hT, ← image_relabel κ e d f added, hf]
    exact t.property.2.1
  let s : ArrangementSection ι κ m original added :=
    ⟨(f, T), hsubset, hdisjoint, by simpa [T] using t.property.2.2⟩
  exact ⟨s, Subtype.ext (Prod.ext hf hT)⟩

@[simp]
theorem arrangementSectionEval_relabel (e : ι ≃ ι') (d : κ ≃ κ') {m : ℕ}
    {original : Finset ι} {added : Finset κ} (s : ArrangementSection ι κ m original added)
    (a : CoordinateRing R ι κ) :
    arrangementSectionEval R ι' κ' (arrangementSectionRelabel κ e d s) (polygraphRelabelEquiv R κ e d a) =
      originalOrderedRelabelEquiv R e (arrangementSectionEval R ι κ s a) := by
  have hf : (e ∘ s.val.1 ∘ d.symm) ∘ d = e ∘ s.val.1 := by
    funext j
    simp
  change eraseHorizontal R ι' (s.val.2.map e.toEmbedding)
    (restrict R ι' κ' (e ∘ s.val.1 ∘ d.symm)
      (addedRelabelEquiv R ι' d (originalRelabelEquiv R κ e a))) =
    originalOrderedRelabelEquiv R e (eraseHorizontal R ι s.val.2 (restrict R ι κ s.val.1 a))
  rw [restrict_addedRelabelEquiv, hf, restrict_originalRelabelEquiv]
  exact DFunLike.congr_fun (eraseHorizontal_originalOrderedRelabel R e s.val.2) _

/-- The actual arrangement ideal is carried to the arrangement on the relabelled sets. -/
theorem map_arrangementIdeal_polygraphRelabelEquiv (e : ι ≃ ι') (d : κ ≃ κ')
    (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (arrangementIdeal R ι κ m original added).map (polygraphRelabelEquiv R κ e d).toRingHom =
      arrangementIdeal R ι' κ' m (original.map e.toEmbedding) (added.map d.toEmbedding) := by
  let E := polygraphRelabelEquiv R κ e d
  ext a
  obtain ⟨p, rfl⟩ := E.surjective a
  have hm : E p ∈ (arrangementIdeal R ι κ m original added).map E.toRingHom ↔
      p ∈ arrangementIdeal R ι κ m original added := Ideal.apply_mem_of_equiv_iff (f := E.toRingEquiv)
  change E p ∈ (arrangementIdeal R ι κ m original added).map E.toRingHom ↔ _
  rw [hm, mem_arrangementIdeal_iff, mem_arrangementIdeal_iff]
  constructor
  · intro h t
    obtain ⟨s, rfl⟩ := arrangementSectionRelabel_isSurjective κ e d t
    change arrangementSectionEval R ι' κ' (arrangementSectionRelabel κ e d s) (polygraphRelabelEquiv R κ e d p) = 0
    rw [arrangementSectionEval_relabel, h s, map_zero]
  · intro h s
    apply (originalOrderedRelabelEquiv R e).injective
    rw [map_zero, ← arrangementSectionEval_relabel R κ e d s]
    exact h (arrangementSectionRelabel κ e d s)

/-- Transport of the original labels alone carries the actual arrangement ideal along. -/
theorem map_arrangementIdeal_originalRelabelEquiv (e : ι ≃ ι') (m : ℕ)
    (original : Finset ι) (added : Finset κ) :
    (arrangementIdeal R ι κ m original added).map (originalRelabelEquiv R κ e).toRingHom =
      arrangementIdeal R ι' κ m (original.map e.toEmbedding) added := by
  have hE : polygraphRelabelEquiv R κ e (Equiv.refl κ) = originalRelabelEquiv R κ e := by
    apply AlgEquiv.ext
    intro a
    apply toSections_injective R ι' κ
    funext f
    change restrict R ι' κ f (addedRelabelEquiv R ι' (Equiv.refl κ) (originalRelabelEquiv R κ e a)) = _
    rw [restrict_addedRelabelEquiv]
    rfl
  have hAdded : added.map (Equiv.refl κ).toEmbedding = added := Finset.map_refl
  simpa only [hE, hAdded] using
    map_arrangementIdeal_polygraphRelabelEquiv R κ e (Equiv.refl κ) m original added

end Arrangement

end QtSelection.Geometry.Polygraph
