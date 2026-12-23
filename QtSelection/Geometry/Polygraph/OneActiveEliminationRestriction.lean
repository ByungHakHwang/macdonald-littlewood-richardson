import QtSelection.Geometry.Polygraph.OneActiveElimination

/-!
# Restricting the split elimination relations to actual sections
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (α β κ : Type*) [DecidableEq α]
variable (h : β → α) (oldOutside : Finset β) (oldInside : Finset κ)

local notation "ι" => (α ⊕ Fin 2)
local notation "κ'" => (β ⊕ κ)
local notation "A" => CoordinateRing K ι κ'
local notation "W" => CoordinateRing K (Fin 2) κ
local notation "P" => MvPolynomial (α × Bool) W
local notation "B" => OrderedRing K ι
local notation "F" => oneActiveFamily α (Fin 2) β κ h
local notation "E" => oneActivePolynomialEquiv K α (Fin 2) β κ h
local notation "O" => outsideOrderedPolynomialEquiv K α (Fin 2)
local notation "qₐ" => assignmentFamilyQuotientMap K ι κ' F
local notation "extend" f:max => oneActiveExtendAssignment α (Fin 2) β κ h f
local notation "added" => oneActiveAddedLabels β κ oldOutside oldInside
local notation "T" o:max => (Finset.toLeft o \ oldOutside.image h)

/-- The projection of the actual polygraph onto a family with one active cluster. -/
def oneActiveEliminationProjection : A →ₐ[K] P := (E).toAlgHom.comp qₐ

local notation "π" => oneActiveEliminationProjection K α β κ h

omit [DecidableEq α] in
theorem oneActiveEliminationProjection_surjective : Function.Surjective π :=
  (E).surjective.comp (assignmentFamilyQuotientMap_surjective K ι κ' F)

private def splitSectionRestriction (f : κ → Fin 2) : P →ₐ[K] B :=
  (oneActiveSectionEval K α (Fin 2) β κ h f).comp (E).symm.toAlgHom

local notation "ρ" f:max => splitSectionRestriction K α β κ h f

omit [DecidableEq α] in
private theorem splitSectionRestriction_projection (f : κ → Fin 2) (a : A) :
    (ρ f) (π a) = restrict K ι κ' (extend f) a := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := relations K ι κ') a
  simp [splitSectionRestriction, oneActiveEliminationProjection]

omit [DecidableEq α] in
private theorem splitSectionRestriction_X (f : κ → Fin 2) (i : α) (b : Bool) :
    (ρ f) (X (i, b)) = X (Sum.inl i, b) := by
  rw [← oneActivePolynomialEquiv_X_outside K α (Fin 2) β κ h i b]
  change oneActiveSectionEval K α (Fin 2) β κ h f
    ((E).symm ((E) (Ideal.Quotient.mk _ (X (.inl (.inl i, b)))))) = _
  rw [AlgEquiv.symm_apply_apply, oneActiveSectionEval_mk]
  simp [sectionEval]

omit [DecidableEq α] in
private theorem splitSectionRestriction_C (f : κ → Fin 2) (a : W) :
    O ((ρ f) (C a)) = C (restrict K (Fin 2) κ f a) := by
  change O (oneActiveSectionEval K α (Fin 2) β κ h f ((E).symm (C a))) = _
  rw [outsideOrderedPolynomialEquiv_oneActiveSectionEval, AlgEquiv.apply_symm_apply, map_C]
  rfl

private def splitSpecialEval (f : κ → Fin 2) (j : ι) : Polynomial P →+* B :=
  Polynomial.eval₂RingHom (((eraseHorizontal K ι {j}).comp (ρ f)).toRingHom) (X (j, true))

local notation "ψ" f:max j:max => splitSpecialEval K α β κ h f j

private theorem splitSpecialEval_map_projection (f : κ → Fin 2) (j : ι) (p : Polynomial A) :
    (ψ f j) (p.map (π).toRingHom) = specialArrangementEval K ι κ' (extend f) j p := by
  change (p.map (π).toRingHom).eval₂ (((eraseHorizontal K ι {j}).comp (ρ f)).toRingHom) _ = _
  rw [Polynomial.eval₂_map]
  change p.eval₂ _ _ = p.eval₂ _ _
  congr 1
  apply RingHom.ext
  intro a
  change eraseHorizontal K ι {j} ((ρ f) (π a)) = _
  rw [splitSectionRestriction_projection]
  rfl

omit [DecidableEq α] in
private theorem eval₂_X_sub_C {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : R) (y : S) :
    (Polynomial.X - Polynomial.C c : Polynomial R).eval₂ φ y = y - φ c := by
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]

private theorem outsideSpecialSectionIdeal_le_ker (f : κ → Fin 2) (j : α) :
    outsideSpecialSectionIdeal W α j ≤ RingHom.ker (ψ f (Sum.inl j)) := by
  apply Ideal.span_le.mpr
  intro p hp
  change p ∈ ({Polynomial.C (MvPolynomial.X (j, false)),
    Polynomial.X - Polynomial.C (MvPolynomial.X (j, true))} : Set (Polynomial P)) at hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · change (Polynomial.C (X (j, false))).eval₂ _ _ = 0
    rw [Polynomial.eval₂_C]
    change eraseHorizontal K ι {Sum.inl j} ((ρ f) (X (j, false))) = 0
    rw [splitSectionRestriction_X]
    simp
  · rw [Set.mem_singleton_iff.mp hp]
    let : CommRing P := inferInstance
    let : CommRing B := inferInstance
    let φ := (((eraseHorizontal K ι {Sum.inl j}).comp (ρ f)).toRingHom)
    let y : B := X (Sum.inl j, true)
    change (Polynomial.X - Polynomial.C (X (j, true)) : Polynomial P).eval₂ φ y = 0
    rw [eval₂_X_sub_C]
    change X (Sum.inl j, true) - eraseHorizontal K ι {Sum.inl j} ((ρ f) (X (j, true))) = 0
    rw [splitSectionRestriction_X]
    simp

private theorem splitSpecialEval_inside_map (f : κ → Fin 2) (j : Fin 2) (p : Polynomial W) :
    O ((ψ f (Sum.inr j)) (p.map (MvPolynomial.C : W →+* P))) =
      C (specialArrangementEval K (Fin 2) κ f j p) := by
  change (O).toRingHom ((p.map (MvPolynomial.C : W →+* P)).eval₂
    (((eraseHorizontal K ι {Sum.inr j}).comp (ρ f)).toRingHom) _) =
      C (p.eval₂ ((eraseHorizontal K (Fin 2) {j}).comp (restrict K (Fin 2) κ f)).toRingHom _)
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂ _ _ (O).toRingHom, Polynomial.hom_eval₂ _ _ MvPolynomial.C]
  congr 1
  · apply RingHom.ext
    intro a
    change O (eraseHorizontal K ι {Sum.inr j} ((ρ f) (C a))) =
      C (eraseHorizontal K (Fin 2) {j} (restrict K (Fin 2) κ f a))
    rw [outsideOrderedPolynomialEquiv_erase_inside, splitSectionRestriction_C, map_C]
    rfl
  · exact outsideOrderedPolynomialEquiv_X_inside K α (Fin 2) j true

variable [DecidableEq β] [DecidableEq κ]

private theorem image_outside (f : κ → Fin 2) (j : α) :
    Sum.inl j ∈ (added).image (extend f) ↔ j ∈ oldOutside.image h := by
  classical
  constructor
  · intro hi
    obtain ⟨u | u, hu, he⟩ := Finset.mem_image.mp hi
    · exact Finset.mem_image.mpr
        ⟨u, by simpa [oneActiveAddedLabels, Finset.mem_map] using hu, Sum.inl_injective he⟩
    · simp [oneActiveExtendAssignment] at he
  · intro hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr
      ⟨Sum.inl u, by simp [oneActiveAddedLabels, Finset.mem_map, hu], rfl⟩

/-- After projecting onto the split component, a split special relation
vanishes on all actual special sections belonging to that component. -/
theorem specialArrangementEval_of_split_relation (original : Finset ι) (f : κ → Fin 2)
    (j : ι) (hj : j ∈ original) (hOld : j ∉ (added).image (extend f)) (p : Polynomial A)
    (hp : p.map (π).toRingHom ∈ oneActiveSpecialRelationIdeal K α β κ h oldOutside oldInside original) :
    specialArrangementEval K ι κ' (extend f) j p = 0 := by
  rw [← splitSpecialEval_map_projection]
  rcases j with a | j
  · have hMem : a ∈ T original := Finset.mem_sdiff.mpr
      ⟨Finset.mem_toLeft.mpr hj, fun ha ↦ hOld ((image_outside α β κ h oldOutside oldInside f a).mpr ha)⟩
    exact outsideSpecialSectionIdeal_le_ker K α β κ h f a
      (Ideal.mem_iInf.mp hp.1 ⟨a, hMem⟩)
  · let S := SpecialArrangementSection (Fin 2) κ original.toRight oldInside
    have hs : j ∉ oldInside.image f := by
      intro hm
      exact hOld ((oneActiveAddedLabels_mem_image_inside α (Fin 2) β κ h oldOutside oldInside f j).mpr hm)
    let s : S := ⟨(f, j), Finset.mem_toRight.mpr hj, hs⟩
    have hMap : (specialArrangementIdeal K (Fin 2) κ original.toRight oldInside).map
        (Polynomial.mapRingHom (MvPolynomial.C : W →+* P)) ≤ RingHom.ker (ψ f (Sum.inr j)) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro g hg
      change (ψ f (Sum.inr j)) (g.map (MvPolynomial.C : W →+* P)) = 0
      apply (O).injective
      rw [splitSpecialEval_inside_map, map_zero,
        (mem_specialArrangementIdeal_iff K (Fin 2) κ _ _ g).mp hg s, map_zero]
    exact hMap hp.2

omit [DecidableEq α] [DecidableEq β] [DecidableEq κ] in
private theorem exists_poly_lift_degree_le {A₁ P₁ : Type*} [CommSemiring A₁] [CommSemiring P₁]
    (e : A₁ →+* P₁) (he : Function.Surjective e) (p : Polynomial P₁) :
    ∃ lift : Polynomial A₁, lift.map e = p ∧ lift.natDegree ≤ p.natDegree := by
  classical
  let u (i : ℕ) := Classical.choose (he (p.coeff i))
  have hu (i : ℕ) : e (u i) = p.coeff i := Classical.choose_spec (he (p.coeff i))
  let lift := ∑ i ∈ p.support, Polynomial.monomial i (u i)
  refine ⟨lift, ?_, Polynomial.natDegree_sum_le_of_forall_le _ _ ?_⟩
  · rw [Polynomial.map_sum]
    simp only [Polynomial.map_monomial, hu]
    exact p.sum_monomial_eq
  · intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp i hi)

/-- Multiplication by a function supported on a single collision component
lifts arrangement functions to actual bounded elimination coefficients. -/
theorem mul_mem_specialArrangement_partialEliminationIdeal_of_supported_on_oneActiveFamily
    (m : ℕ) (original : Finset ι) (a z : A)
    (ha : a ∈ arrangementIdeal K ι κ' m original added)
    (hz : ∀ f : κ' → ι, f ∉ F → restrict K ι κ' f z = 0) :
    z * a ∈ partialEliminationIdeal (specialArrangementIdeal K ι κ' original added) m := by
  classical
  cases m with
  | zero =>
    rw [arrangementIdeal_zero, Ideal.mem_bot] at ha
    simp [ha]
  | succ d =>
    have hFiltered : a ∈ filteredArrangementIdeal K ι κ' (d + 1) original added F := by
      apply Ideal.mem_iInf.mpr
      intro s
      exact (mem_arrangementIdeal_iff K ι κ' (d + 1) original added a).mp ha s.val
    have hModel : π a ∈ oneActiveArrangementDecomposition K α (Fin 2) β κ h oldOutside oldInside
        (d + 1) original := by
      rw [← map_oneActiveFilteredArrangement_eq_decomposition K α (Fin 2) β κ h oldOutside oldInside]
      exact Ideal.mem_map_of_mem _ hFiltered
    obtain ⟨p, hp, hpd, hpc⟩ := mem_partialEliminationIdeal_succ.mp
      (oneActiveArrangementDecomposition_le_partialEliminationIdeal K α β κ h oldOutside oldInside
        (d + 1) original hModel)
    obtain ⟨q₀, hq, hqd⟩ := exists_poly_lift_degree_le (π).toRingHom
      (oneActiveEliminationProjection_surjective K α β κ h) p
    have hLift : π (q₀.coeff d) = π a := by
      change (π).toRingHom (q₀.coeff d) = _
      rw [← Polynomial.coeff_map, hq, hpc]
    let q₁ := Polynomial.C z * q₀
    apply mem_partialEliminationIdeal_succ.mpr
    refine ⟨q₁, (mem_specialArrangementIdeal_iff K ι κ' original added q₁).mpr ?_,
      (Polynomial.natDegree_C_mul_le _ _).trans (hqd.trans hpd), ?_⟩
    · intro s
      let f := s.val.1
      let j := s.val.2
      let ev := specialArrangementEval K ι κ' f j
      change ev (Polynomial.C z * q₀) = 0
      rw [map_mul]
      by_cases hf : f ∈ F
      · obtain ⟨g, hg⟩ := exists_oneActiveExtendAssignment_eq α (Fin 2) β κ h f hf
        have hp' : q₀.map (π).toRingHom ∈ oneActiveSpecialRelationIdeal K α β κ h oldOutside oldInside original :=
          hq.symm ▸ hp
        have he : ev q₀ = 0 := by
          change specialArrangementEval K ι κ' f j q₀ = 0
          rw [← hg]
          have hOld : j ∉ (added).image (extend g) := by
            rw [hg]
            exact s.property.2
          exact specialArrangementEval_of_split_relation K α β κ h oldOutside oldInside original g j
            s.property.1 hOld q₀ hp'
        rw [he, mul_zero]
      · have he : ev (Polynomial.C z) = 0 := by
          change (Polynomial.C z).eval₂ (((eraseHorizontal K ι {j}).comp (restrict K ι κ' f)).toRingHom) _ = 0
          rw [Polynomial.eval₂_C]
          change eraseHorizontal K ι {j} (restrict K ι κ' f z) = 0
          rw [hz f hf, map_zero]
        rw [he, zero_mul]
    · change (Polynomial.C z * q₀).coeff d = z * a
      rw [Polynomial.coeff_C_mul]
      apply toSections_injective K ι κ'
      funext f
      change restrict K ι κ' f (z * q₀.coeff d) = restrict K ι κ' f (z * a)
      rw [map_mul, map_mul]
      by_cases hf : f ∈ F
      · obtain ⟨g, hg⟩ := exists_oneActiveExtendAssignment_eq α (Fin 2) β κ h f hf
        rw [← hg, ← splitSectionRestriction_projection K α β κ h g (q₀.coeff d),
          ← splitSectionRestriction_projection K α β κ h g a, hLift]
      · rw [hz f hf, zero_mul, zero_mul]

end QtSelection.Geometry.Polygraph
