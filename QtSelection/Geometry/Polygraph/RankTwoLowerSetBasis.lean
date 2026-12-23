import QtSelection.Geometry.Polygraph.RankTwoArrangementSum

/-!
# The rank-two common basis with any finite ordered set of added labels
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph.RankTwo

variable (K : Type*) [Field K] {κ : Type*} [LinearOrder κ] {l : ℕ}

local notation "V" => VerticalRing K (Fin 2)
local notation "A" => CoordinateRing K (Fin 2) κ
local notation "A'" => CoordinateRing K (Fin 2) (Fin l)

variable (d : κ ≃o Fin l)

private def addedRelabelOverVertical : A ≃ₐ[V] A' where
  __ := (addedRelabelEquiv K (Fin 2) d.toEquiv).toRingEquiv
  commutes' := by
    intro r
    change addedRelabelEquiv K (Fin 2) d.toEquiv
      (originalCoordinates K (Fin 2) κ (MvPolynomial.rename (fun i : Fin 2 ↦ (i, true)) r)) = _
    exact addedRelabelEquiv_originalCoordinates K (Fin 2) d.toEquiv _

/-- A transport of the canonical basis using the increasing enumeration. -/
def lowerSetCanonicalBasis : Module.Basis (BasisIndex l) V A :=
  (canonicalBasis K l).map (addedRelabelOverVertical K d).symm.toLinearEquiv

private theorem map_arrangementIdeal_eq_prefix (m : ℕ) (original : Finset (Fin 2)) (added : Finset κ)
    (ho : IsLowerSet (original : Set (Fin 2))) (ha : IsLowerSet (added : Set κ)) :
    (arrangementIdeal K (Fin 2) κ m original added).map
      (addedRelabelOverVertical K d).toRingHom = prefixArrangementIdeal K 2 l m original.card added.card := by
  have h := map_arrangementIdeal_polygraphRelabelEquiv K κ (Equiv.refl (Fin 2)) d.toEquiv m original added
  rw [map_labelPrefix_of_orderIso d added ha] at h
  change (arrangementIdeal K (Fin 2) κ m original added).map
      (addedRelabelOverVertical K d).toRingHom =
    arrangementIdeal K (Fin 2) (Fin l) m (labelPrefix 2 original.card) (labelPrefix l added.card)
  have hId : original.map (Equiv.refl (Fin 2)).toEmbedding = original := by simp
  have hOriginal : original.map (Equiv.refl (Fin 2)).toEmbedding =
      labelPrefix 2 original.card := hId.trans (eq_labelPrefix_card_of_isLowerSet original ho)
  have hE : polygraphRelabelEquiv K κ (Equiv.refl (Fin 2)) d.toEquiv =
      addedRelabelEquiv K (Fin 2) d.toEquiv := by
    apply AlgEquiv.ext
    intro a
    change addedRelabelEquiv K (Fin 2) d.toEquiv
      (originalRelabelEquiv K κ (Equiv.refl (Fin 2)) a) = _
    apply congrArg
    apply toSections_injective K (Fin 2) κ
    funext f
    change restrict K (Fin 2) κ f (originalRelabelEquiv K κ (Equiv.refl (Fin 2)) a) =
      restrict K (Fin 2) κ f a
    have h := restrict_originalRelabelEquiv K κ (Equiv.refl (Fin 2)) f a
    have hOrdered : (originalOrderedRelabelEquiv K (Equiv.refl (Fin 2))).toAlgHom =
        AlgHom.id K (OrderedRing K (Fin 2)) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, b⟩
      simp
    change restrict K (Fin 2) κ f (originalRelabelEquiv K κ (Equiv.refl (Fin 2)) a) =
      (originalOrderedRelabelEquiv K (Equiv.refl (Fin 2))).toAlgHom (restrict K (Fin 2) κ f a) at h
    rwa [hOrdered] at h
  rw [hOriginal, hE] at h
  exact h

/-- Every pair of lower label sets uses the same transported rank-two basis. -/
theorem arrangementIdeal_eq_span_lowerSetCanonicalBasis (m : ℕ) (original : Finset (Fin 2))
    (added : Finset κ) (ho : IsLowerSet (original : Set (Fin 2))) (ha : IsLowerSet (added : Set κ)) :
    (arrangementIdeal K (Fin 2) κ m original added).restrictScalars V =
      basisSubsetSpan (lowerSetCanonicalBasis K d) (arrangementSelected l m original.card added.card) := by
  let E := addedRelabelOverVertical K d
  let I := arrangementIdeal K (Fin 2) κ m original added
  let J := prefixArrangementIdeal K 2 l m original.card added.card
  have he : I.map E.toRingHom = J := map_arrangementIdeal_eq_prefix K d m original added ho ha
  have hSub : (J.restrictScalars V).map E.symm.toLinearMap = I.restrictScalars V := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      have h := (Ideal.apply_mem_of_equiv_iff (I := I) (f := E.toRingEquiv)
        (x := E.symm b))
      change E (E.symm b) ∈ I.map E.toRingHom ↔ E.symm b ∈ I at h
      rw [E.apply_symm_apply, he] at h
      exact h.mp hb
    · intro ha
      refine ⟨E a, ?_, E.symm_apply_apply a⟩
      change E a ∈ J
      rw [← he]
      exact Ideal.mem_map_of_mem _ ha
  rw [← hSub, arrangementIdeal_eq_span_canonicalBasis, Submodule.map_span, basisSubsetSpan,
]
  simp only [Set.image_image]
  rfl

include d in
/-- The sum of two such ideals is radical, without choosing a label enumeration
in the resulting assertion. -/
theorem lowerSetArrangementIdeal_sup_isRadical (m₁ m₂ : ℕ) (original₁ original₂ : Finset (Fin 2))
    (added₁ added₂ : Finset κ) (ho₁ : IsLowerSet (original₁ : Set (Fin 2)))
    (ho₂ : IsLowerSet (original₂ : Set (Fin 2))) (ha₁ : IsLowerSet (added₁ : Set κ))
    (ha₂ : IsLowerSet (added₂ : Set κ)) :
    (arrangementIdeal K (Fin 2) κ m₁ original₁ added₁ ⊔
      arrangementIdeal K (Fin 2) κ m₂ original₂ added₂).IsRadical := by
  let E := addedRelabelOverVertical K d
  let I := arrangementIdeal K (Fin 2) κ m₁ original₁ added₁ ⊔
    arrangementIdeal K (Fin 2) κ m₂ original₂ added₂
  have hMap : I.map E.toRingHom =
      prefixArrangementIdeal K 2 l m₁ original₁.card added₁.card ⊔
      prefixArrangementIdeal K 2 l m₂ original₂.card added₂.card := by
    change (_ ⊔ _ : Ideal A).map E.toRingHom = _
    rw [Ideal.map_sup, map_arrangementIdeal_eq_prefix K d m₁ original₁ added₁ ho₁ ha₁,
      map_arrangementIdeal_eq_prefix K d m₂ original₂ added₂ ho₂ ha₂]
  have hr : (I.map E.toRingHom).IsRadical :=
    hMap.symm ▸ prefixArrangementIdeal_sup_isRadical K l m₁ original₁.card added₁.card
      m₂ original₂.card added₂.card
  have h := hr.comap E.toRingHom
  rwa [Ideal.comap_map_of_bijective E.toRingHom E.bijective] at h

end QtSelection.Geometry.Polygraph.RankTwo
