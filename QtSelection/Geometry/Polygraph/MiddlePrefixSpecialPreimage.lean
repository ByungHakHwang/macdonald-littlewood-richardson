import QtSelection.Geometry.Polygraph.OriginalTypeRelabel
import QtSelection.Geometry.Polygraph.ArrangementPointScheme
import QtSelection.Geometry.Polygraph.SpecialArrangementUniqueSectionOpen
import QtSelection.Geometry.Polygraph.SpecialArrangementPresentation

/-!
# Pulling back the preceding prefix after deleting the distinguished label

The larger added-label type is written `Unit ⊕ κ`, with the distinguished
label in the first summand. Prescribing a ground arrangement and then
forcing this label onto the vertical axis gives the special preimage in
the first paragraph of Haiman's Lemma 4.10.7.
-/

noncomputable section

open MvPolynomial


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing R ι (Unit ⊕ κ)
local notation "D" => CoordinateRing R ι κ
local notation "π" => Ideal.Quotient.mk (relations R ι (Unit ⊕ κ))
local notation "π₀" => Ideal.Quotient.mk (relations R ι κ)
local notation "ins" => addedRelabelHom R ι (Sum.inr : κ → Unit ⊕ κ)

private theorem image_map_addedInr (earlier : Finset κ) (f : Unit ⊕ κ → ι) :
    (earlier.map Function.Embedding.inr).image f = earlier.image (f ∘ Sum.inr) := by
  classical
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

/-- Extending the added labels preserves the arrangement ideal's equations. -/
theorem map_arrangementIdeal_addedInr_le (m : ℕ) (original : Finset ι) (earlier : Finset κ) :
    (arrangementIdeal R ι κ m original earlier).map (ins).toRingHom ≤
      arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  apply (mem_arrangementIdeal_iff R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) _).mpr
  intro s
  have hIm := image_map_addedInr ι κ earlier s.val.1
  let t : ArrangementSection ι κ m original earlier := ⟨(s.val.1 ∘ Sum.inr, s.val.2),
    s.property.1, hIm ▸ s.property.2.1, s.property.2.2⟩
  have hz := (mem_arrangementIdeal_iff R ι κ m original earlier a).mp ha t
  change eraseHorizontal R ι s.val.2 (restrict R ι (Unit ⊕ κ) s.val.1 (ins a)) = 0
  rw [restrict_addedRelabelHom]
  exact hz

/-- The reduced inverse image along deletion of the distinguished added
label is the arrangement in the enlarged polygraph. -/
theorem radical_map_arrangementIdeal_addedInr_eq [IsReduced R] [Finite ι] [Finite κ]
    (m : ℕ) (original : Finset ι) (earlier : Finset κ) :
    ((arrangementIdeal R ι κ m original earlier).map (ins).toRingHom).radical =
      arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) := by
  classical
  apply le_antisymm
  · apply (arrangementIdeal_isRadical R ι (Unit ⊕ κ) m original _).radical_le_iff.mpr
    exact map_arrangementIdeal_addedInr_le R ι κ m original earlier
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hP
    let _ : P.IsPrime := hP.2
    let e := Ideal.Quotient.mkₐ R P
    let o := e.comp (originalCoordinates R ι (Unit ⊕ κ))
    obtain ⟨g, hg⟩ := exists_sectionAtPrime R ι (Unit ⊕ κ) P
    have hGround : arrangementIdeal R ι κ m original earlier ≤ P.comap (ins).toRingHom :=
      Ideal.map_le_iff_le_comap.mp hP.1
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : Finite (ArrangementSection ι κ m original earlier) := Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨s, hs⟩ := (iInf_le_prime_iff_exists_le
      (fun t : ArrangementSection ι κ m original earlier ↦ RingHom.ker (arrangementSectionEval R ι κ t).toRingHom)
      (Ideal.IsPrime.comap (ins).toRingHom)).mp hGround
    let T := s.val.2
    let f : Unit ⊕ κ → ι := Sum.elim (fun _ ↦ g (.inl ())) s.val.1
    have hIm : (earlier.map Function.Embedding.inr).image f = earlier.image s.val.1 :=
      image_map_addedInr ι κ earlier f
    let t : ArrangementSection ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) :=
      ⟨(f, T), s.property.1, hIm.symm ▸ s.property.2.1, s.property.2.2⟩
    have ho (i : ι) (b : Bool) : o (X (i, b)) = e (π (X (.inl (i, b)))) := by
      simp [o, originalCoordinates]
    have hHor (i : ι) (hi : i ∈ T) : o (X (i, false)) = 0 := by
      let p : AmbientRing R ι κ := X (.inl (i, false))
      have hmem : π₀ p ∈ RingHom.ker (arrangementSectionEval R ι κ s).toRingHom := by
        change eraseHorizontal R ι T (restrict R ι κ s.val.1 (π₀ p)) = 0
        simp [p, hi]
      have hzero : e (ins (π₀ p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hs hmem)
      rw [ho]
      simpa [p, addedRelabelHom_mk, addedRelabelVariable] using hzero
    have hErase (i : ι) (b : Bool) : o (eraseHorizontal R ι T (X (i, b))) = o (X (i, b)) := by
      cases b with
      | false =>
        by_cases hi : i ∈ T
        · rw [eraseHorizontal_horizontal, ite_eq_left hi, map_zero, hHor i hi]
        · rw [eraseHorizontal_horizontal, ite_eq_right hi]
      | true => rw [eraseHorizontal_vertical]
    have hOld (j : κ) (b : Bool) : e (π (X (.inr (.inr j, b)))) = o (X (s.val.1 j, b)) := by
      let p : AmbientRing R ι κ := X (.inr (j, b)) - X (.inl (s.val.1 j, b))
      have hmem : π₀ p ∈ RingHom.ker (arrangementSectionEval R ι κ s).toRingHom := by
        change eraseHorizontal R ι T (restrict R ι κ s.val.1 (π₀ p)) = 0
        simp [p]
      have hzero : e (ins (π₀ p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hs hmem)
      rw [ho]
      simpa [p, addedRelabelHom_mk, addedRelabelVariable, sub_eq_zero] using hzero
    have hNew (b : Bool) : e (π (X (.inr (.inl (), b)))) = o (X (g (.inl ()), b)) := by
      let p : AmbientRing R ι (Unit ⊕ κ) := X (.inr (.inl (), b)) - X (.inl (g (.inl ()), b))
      have hmem : π p ∈ RingHom.ker (restrict R ι (Unit ⊕ κ) g).toRingHom := by
        change restrict R ι (Unit ⊕ κ) g (π p) = 0
        simp [p]
      have hzero : e (π p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hg hmem)
      rw [ho]
      simpa [p, sub_eq_zero] using hzero
    have hComp : o.comp ((eraseHorizontal R ι T).comp (sectionEval R ι (Unit ⊕ κ) f)) =
        e.comp (Ideal.Quotient.mkₐ R (relations R ι (Unit ⊕ κ))) := by
      apply MvPolynomial.algHom_ext
      rintro (⟨i, b⟩ | ⟨j, b⟩)
      · simp only [AlgHom.comp_apply, sectionEval_original]
        rw [hErase, ho]
        rfl
      · simp only [AlgHom.comp_apply, sectionEval_additional]
        rw [hErase]
        rcases j with ⟨⟩ | j
        · exact (hNew b).symm
        · exact (hOld j b).symm
    intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hz := (mem_arrangementIdeal_iff R ι (Unit ⊕ κ) m original _ _).mp ha t
    change eraseHorizontal R ι T (sectionEval R ι (Unit ⊕ κ) f p) = 0 at hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hp := DFunLike.congr_fun hComp p
    change o (eraseHorizontal R ι T (sectionEval R ι (Unit ⊕ κ) f p)) = e (π p) at hp
    rw [hz, map_zero] at hp
    exact hp.symm

section SpecialPresentation

variable [Fintype ι]

local notation "P" => AmbientRing R ι (Unit ⊕ κ)
local notation "I" => relations R ι (Unit ⊕ κ)
local notation "c" => Sum.inr (Sum.inl ())

/-- The added horizontal coordinate of the distinguished label. -/
def distinguishedAddedHorizontalIdeal : Ideal A :=
  Ideal.span {π (X (.inr (.inl (), false)))}

local notation "H" => distinguishedAddedHorizontalIdeal R ι κ
local notation "S" => SpecialArrangementRing R ι κ (Finset.univ : Finset ι) ∅
local notation "G" => Ideal.span {horizontalVariable R ι (Unit ⊕ κ) c}

omit [DecidableEq ι] [Fintype ι] in
private theorem distinguishedCut_map : (G).map (Ideal.Quotient.mkₐ R I) = H := by
  change (G).map (Ideal.Quotient.mk I) = H
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private theorem fullSpecialFamily_cut :
    I ⊔ G = horizontalCoordinateIdeal R ι (Unit ⊕ κ)
      (specialArrangementFamily ι κ (Finset.univ : Finset ι) ∅) c := by
  have h : specialArrangementFamily ι κ (Finset.univ : Finset ι) ∅ = Set.univ := by
    ext f
    simp [specialArrangementFamily]
  rw [h, horizontalCoordinateIdeal, assignmentFamilyRelations_univ]

/-- The full special arrangement is the ambient polygraph cut by the
horizontal coordinate of its distinguished label. -/
def distinguishedCutSpecialArrangementEquiv : (A ⧸ H) ≃ₐ[R] S :=
  (Ideal.quotientEquivAlgOfEq R (distinguishedCut_map R ι κ).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ R I G).trans
      ((Ideal.quotientEquivAlgOfEq R (fullSpecialFamily_cut R ι κ)).trans
        (specialArrangementPresentationEquiv R ι κ (Finset.univ : Finset ι) ∅)))

@[simp]
theorem distinguishedCutSpecialArrangementEquiv_mk_ground (a : D) :
    distinguishedCutSpecialArrangementEquiv R ι κ (Ideal.Quotient.mk H (ins a)) = algebraMap D S a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [addedRelabelHom_mk, distinguishedCutSpecialArrangementEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  change (specialArrangementPresentationEquiv R ι κ (Finset.univ : Finset ι) ∅)
    ((Ideal.quotientEquivAlgOfEq R (fullSpecialFamily_cut R ι κ))
      ((DoubleQuot.quotQuotEquivQuotSup I G)
        (DoubleQuot.quotQuotMk I G (rename (addedRelabelVariable ι (Sum.inr : κ → Unit ⊕ κ)) p)))) = _
  rw [DoubleQuot.quotQuotEquivQuotSup_quotQuotMk, Ideal.quotientEquivAlgOfEq_mk]
  have h : addedRelabelVariable ι (Sum.inr : κ → Unit ⊕ κ) = specialArrangementGroundVariable ι κ := by
    funext x
    rcases x with ⟨i, b⟩ | ⟨j, b⟩ <;> rfl
  rw [h]
  exact specialArrangementPresentationEquiv_mk_ground R ι κ (Finset.univ : Finset ι) ∅ p

end SpecialPresentation

section QuotientAlgebra

variable {V A₁ A₂ : Type*} [CommRing V] [CommRing A₁] [CommRing A₂]
  [Algebra V A₁] [Algebra V A₂]

/-- Quotienting by a reduced sum can be performed after either imposed cut. -/
def radicalSupQuotientEquiv (I₁ H₁ : Ideal A₁) (e : (A₁ ⧸ H₁) ≃ₐ[V] A₂) :
    (A₁ ⧸ (I₁ ⊔ H₁).radical) ≃ₐ[V]
      (A₂ ⧸ (I₁.map (e.toRingHom.comp (Ideal.Quotient.mk H₁))).radical) := by
  let q := Ideal.Quotient.mk H₁
  let u := e.toRingHom.comp q
  let L := (I₁ ⊔ H₁).radical
  have hL : H₁ ≤ L := le_sup_right.trans Ideal.le_radical
  have hu : Function.Surjective u := e.surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker u = H₁ := by
    rw [show u = e.toRingHom.comp q from rfl, RingHom.ker_comp_of_injective q e.injective]
    exact Ideal.mk_ker
  have hz : H₁.map u = ⊥ := by
    rw [show u = e.toRingHom.comp q from rfl, ← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot]
  have hmap : (L.map q).map e.toRingHom = (I₁.map u).radical := by
    rw [Ideal.map_map]
    change ((I₁ ⊔ H₁).radical).map u = _
    rw [Ideal.map_radical_of_surjective hu (hk.symm ▸ le_sup_right : RingHom.ker u ≤ I₁ ⊔ H₁),
      Ideal.map_sup, hz, sup_bot_eq]
  refine (DoubleQuot.quotQuotEquivQuotOfLEₐ V hL).symm.trans ?_
  exact Ideal.quotientEquivAlg _ _ e hmap.symm

/-- A reduced quotient is already the quotient by the radical. -/
theorem ideal_radical_eq_of_reducedQuotient (I₁ : Ideal A₁) [IsReduced (A₁ ⧸ I₁)] : I₁.radical = I₁ := by
  apply le_antisymm ?_ Ideal.le_radical
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hn

end QuotientAlgebra

section ReducedPreimage

variable [Fintype ι]

local notation "V" => VerticalRing R ι
local notation "H" => distinguishedAddedHorizontalIdeal R ι κ
local notation "S" => SpecialArrangementRing R ι κ (Finset.univ : Finset ι) ∅

local instance fullSpecialCommRing : CommRing S := by
  let P := Polynomial (CoordinateRing R ι κ)
  let cD : CommRing (CoordinateRing R ι κ) := Ideal.Quotient.commRing (relations R ι κ)
  let _ : CommRing P := @Polynomial.commRing (CoordinateRing R ι κ) cD
  let J : Ideal P := specialArrangementIdeal R ι κ (Finset.univ : Finset ι) ∅
  change CommRing (P ⧸ J)
  exact @Ideal.Quotient.commRing P _ J

local instance fullExtendedGroundIsTwoSided (m : ℕ) (original : Finset ι) (earlier : Finset κ) :
    ((arrangementIdeal R ι κ m original earlier).map (algebraMap D S)).IsTwoSided := by
  constructor
  intro a b ha
  let J := specialArrangementIdeal R ι κ (Finset.univ : Finset ι) ∅
  have h : a * b = b * a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) b
    rw [← map_mul, ← map_mul, mul_comm p q]
  rw [h]
  exact Ideal.mul_mem_left _ b ha

omit [DecidableEq ι] [Fintype ι] in
private theorem addedInr_algebraMap_vertical (v : V) : ins (algebraMap V D v) = algebraMap V A v := by
  let p := rename (R := R) (fun i : ι ↦ (i, true)) v
  change ins (originalCoordinates R ι κ p) = originalCoordinates R ι (Unit ⊕ κ) p
  apply toSections_injective R ι (Unit ⊕ κ)
  funext f
  change restrict R ι (Unit ⊕ κ) f (ins (originalCoordinates R ι κ p)) =
    restrict R ι (Unit ⊕ κ) f (originalCoordinates R ι (Unit ⊕ κ) p)
  rw [restrict_addedRelabelHom]
  exact (DFunLike.congr_fun (restrict_originalCoordinates R ι κ (f ∘ Sum.inr)) p).trans
    (DFunLike.congr_fun (restrict_originalCoordinates R ι (Unit ⊕ κ) f) p).symm

/-- The special-arrangement presentation preserves the vertical scalar ring. -/
def distinguishedCutSpecialArrangementVerticalEquiv : (A ⧸ H) ≃ₐ[V] S :=
  AlgEquiv.ofRingEquiv (f := (distinguishedCutSpecialArrangementEquiv R ι κ).toRingEquiv) fun v ↦ by
    change distinguishedCutSpecialArrangementEquiv R ι κ (Ideal.Quotient.mk H (algebraMap V A v)) = _
    rw [← addedInr_algebraMap_vertical R ι κ v, distinguishedCutSpecialArrangementEquiv_mk_ground]
    rfl

/-- The reduced cut by the distinguished horizontal coordinate is the
reduced inverse image of the chosen ground arrangement in the full special arrangement. -/
def middlePrefixReducedSpecialPreimageEquiv [IsReduced R] [Finite κ]
    (m : ℕ) (original : Finset ι) (earlier : Finset κ) :
    (A ⧸ (arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) ⊔ H).radical) ≃ₐ[V]
      (S ⧸ ((arrangementIdeal R ι κ m original earlier).map (algebraMap D S)).radical) := by
  let I₀ := arrangementIdeal R ι κ m original earlier
  let I₁ := I₀.map (ins).toRingHom
  let I₂ := arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr)
  let E := distinguishedCutSpecialArrangementVerticalEquiv R ι κ
  let u := E.toRingHom.comp (Ideal.Quotient.mk H)
  have hI : I₁.radical = I₂ := radical_map_arrangementIdeal_addedInr_eq R ι κ m original earlier
  have hsum : (I₂ ⊔ H).radical = (I₁ ⊔ H).radical := by
    rw [← hI, Ideal.radical_sup I₁.radical H, Ideal.radical_idem]
    exact (Ideal.radical_sup I₁ H).symm
  have hu : u.comp (ins).toRingHom = algebraMap D S := RingHom.ext fun a ↦
    distinguishedCutSpecialArrangementEquiv_mk_ground R ι κ a
  have hmap : I₁.map u = I₀.map (algebraMap D S) := by
    change (I₀.map (ins).toRingHom).map u = _
    rw [Ideal.map_map, hu]
  exact (Ideal.quotientEquivAlgOfEq V hsum).trans
    ((radicalSupQuotientEquiv I₁ H E).trans
      (Ideal.quotientEquivAlgOfEq V (congrArg Ideal.radical hmap)))

/-- When the special preimage is reduced, the target is the actual extended
ideal quotient, with its unchanged vertical scalar ring. -/
def middlePrefixSpecialPreimageEquiv [IsReduced R] [Finite κ]
    (m : ℕ) (original : Finset ι) (earlier : Finset κ)
    (hReduced : ((arrangementIdeal R ι κ m original earlier).map (algebraMap D S)).radical =
      (arrangementIdeal R ι κ m original earlier).map (algebraMap D S)) :
    (A ⧸ (arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) ⊔ H).radical) ≃ₐ[V]
      (S ⧸ (arrangementIdeal R ι κ m original earlier).map (algebraMap D S)) :=
  (middlePrefixReducedSpecialPreimageEquiv R ι κ m original earlier).trans
    (Ideal.quotientEquivAlgOfEq V hReduced)

/-- Use reducedness of the actual special preimage, as supplied by Haiman's Lemma 4.9.7. -/
def middlePrefixSpecialPreimageEquiv_of_isReduced [IsReduced R] [Finite κ]
    (m : ℕ) (original : Finset ι) (earlier : Finset κ)
    (hReduced : IsReduced (S ⧸ (arrangementIdeal R ι κ m original earlier).map (algebraMap D S))) :
    (A ⧸ (arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) ⊔ H).radical) ≃ₐ[V]
      (S ⧸ (arrangementIdeal R ι κ m original earlier).map (algebraMap D S)) := by
  let : IsReduced (S ⧸ (arrangementIdeal R ι κ m original earlier).map (algebraMap D S)) := hReduced
  exact middlePrefixSpecialPreimageEquiv R ι κ m original earlier (ideal_radical_eq_of_reducedQuotient _)

end ReducedPreimage

section Relabel

variable {κ₁ κ₂ : Type*}

omit [DecidableEq ι] in

private theorem originalRelabelEquiv_refl_local :
    originalRelabelEquiv R κ (Equiv.refl ι) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [originalRelabelEquiv_mk]
  have h : (originalAmbientRelabelEquiv R κ (Equiv.refl ι)).toAlgHom =
      AlgHom.id R (AmbientRing R ι κ) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i, b⟩ | v) <;> simp
  have hp := DFunLike.congr_fun h p
  change originalAmbientRelabelEquiv R κ (Equiv.refl ι) p = p at hp
  rw [hp]
  rfl

/-- Specializing simultaneous relabelling to the additional labels transports
the actual arrangement ideal. -/
theorem map_arrangementIdeal_addedRelabelEquiv (e : κ ≃ κ₁) (m : ℕ)
    (original : Finset ι) (added : Finset κ) :
    (arrangementIdeal R ι κ m original added).map (addedRelabelEquiv R ι e).toRingHom =
      arrangementIdeal R ι κ₁ m original (added.map e.toEmbedding) := by
  have he : polygraphRelabelEquiv R κ (Equiv.refl ι) e = addedRelabelEquiv R ι e := by
    rw [polygraphRelabelEquiv, originalRelabelEquiv_refl_local R ι κ]
    ext a
    rfl
  have hmap : original.map (Equiv.refl ι).toEmbedding = original := Finset.map_refl
  simpa only [he, hmap] using map_arrangementIdeal_polygraphRelabelEquiv R κ (Equiv.refl ι) e m original added

/-- Repositioning the added labels preserves the vertical scalar ring. -/
def addedRelabelVerticalEquiv (e : κ₁ ≃ κ₂) :
    CoordinateRing R ι κ₁ ≃ₐ[VerticalRing R ι] CoordinateRing R ι κ₂ :=
  AlgEquiv.ofRingEquiv (f := (addedRelabelEquiv R ι e).toRingEquiv) fun v ↦ by
    change addedRelabelEquiv R ι e (originalCoordinates R ι κ₁ (rename (fun i : ι ↦ (i, true)) v)) =
      originalCoordinates R ι κ₂ (rename (fun i : ι ↦ (i, true)) v)
    rw [addedRelabelEquiv_originalCoordinates]

end Relabel

section ArbitraryDistinguishedLabel

variable {κ₁ : Type*} [Fintype ι]

local notation "V" => VerticalRing R ι
local notation "H" => distinguishedAddedHorizontalIdeal R ι κ

/-- Transport the reduced prefix cut through any relabelling that puts the
chosen label in the distinguished summand. -/
def distinguishedPrefixRelabelQuotientEquiv (e : κ₁ ≃ Unit ⊕ κ) (t : κ₁)
    (ht : e t = .inl ()) (m : ℕ) (original : Finset ι)
    (earlier₁ : Finset κ₁) (earlier : Finset κ)
    (he : earlier₁.map e.toEmbedding = earlier.map Function.Embedding.inr) :
    (CoordinateRing R ι κ₁ ⧸ (arrangementIdeal R ι κ₁ m original earlier₁ ⊔
      Ideal.span {additionalCoordinate R ι κ₁ (t, false)}).radical) ≃ₐ[V]
      (A ⧸ (arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr) ⊔ H).radical) := by
  let E := addedRelabelVerticalEquiv R ι e
  let I₁ := arrangementIdeal R ι κ₁ m original earlier₁
  let H₁ := Ideal.span {additionalCoordinate R ι κ₁ (t, false)}
  let I₂ := arrangementIdeal R ι (Unit ⊕ κ) m original (earlier.map Function.Embedding.inr)
  have hI : I₁.map E.toRingHom = I₂ := by
    change (arrangementIdeal R ι κ₁ m original earlier₁).map (addedRelabelEquiv R ι e).toRingHom = I₂
    rw [map_arrangementIdeal_addedRelabelEquiv, he]
  have hH : H₁.map E.toRingHom = H := by
    change (Ideal.span {additionalCoordinate R ι κ₁ (t, false)}).map (addedRelabelEquiv R ι e).toRingHom = H
    rw [Ideal.map_span, Set.image_singleton]
    have h := addedRelabelEquiv_additionalCoordinate R ι e t false
    rw [ht] at h
    exact congrArg (fun x : A ↦ Ideal.span {x}) h
  have hker : RingHom.ker E.toRingHom ≤ I₁ ⊔ H₁ := by
    rw [(RingHom.injective_iff_ker_eq_bot E.toRingHom).mp E.injective]
    exact bot_le
  have hJ : ((I₁ ⊔ H₁).radical).map E.toRingHom = (I₂ ⊔ H).radical := by
    calc
      _ = ((I₁ ⊔ H₁).map E.toRingHom).radical :=
        Ideal.map_radical_of_surjective (f := E.toRingHom) E.surjective hker
      _ = _ := by rw [Ideal.map_sup, hI, hH]
  exact Ideal.quotientEquivAlg _ _ E hJ.symm

/-- The reduced preimage comparison for any placement of the distinguished added label. -/
def middlePrefixReducedSpecialPreimageAfterRelabelEquiv [IsReduced R] [Finite κ]
    (e : κ₁ ≃ Unit ⊕ κ) (t : κ₁) (ht : e t = .inl ())
    (m : ℕ) (original : Finset ι) (earlier₁ : Finset κ₁) (earlier : Finset κ)
    (he : earlier₁.map e.toEmbedding = earlier.map Function.Embedding.inr) :=
  (distinguishedPrefixRelabelQuotientEquiv R ι κ e t ht m original earlier₁ earlier he).trans
    (middlePrefixReducedSpecialPreimageEquiv R ι κ m original earlier)

end ArbitraryDistinguishedLabel

end QtSelection.Geometry.Polygraph
