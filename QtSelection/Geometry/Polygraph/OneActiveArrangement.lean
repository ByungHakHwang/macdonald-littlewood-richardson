import QtSelection.Geometry.Polygraph.OneActiveCluster
import QtSelection.Geometry.Polygraph.LocalizedCoordinateCuts
import QtSelection.Geometry.Polygraph.PolynomialCoordinateCuts
import QtSelection.Geometry.Polygraph.SeparatedArrangementRadical

/-!
# The arrangement restricted to one active cluster
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (α ι β κ : Type*)
variable [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq κ]
variable (h : β → α) (oldOutside : Finset β) (oldInside : Finset κ)

local notation "A" => CoordinateRing K (α ⊕ ι) (β ⊕ κ)
local notation "W" => CoordinateRing K ι κ
local notation "P" => MvPolynomial (α × Bool) W
local notation "F" => oneActiveFamily α ι β κ h
local notation "e" => oneActivePolynomialEquiv K α ι β κ h
local notation "q" => assignmentFamilyQuotientMap K (α ⊕ ι) (β ⊕ κ) F
local notation "extAssign" f:max => oneActiveExtendAssignment α ι β κ h f

/-- The earlier added labels are specified separately in each summand. -/
def oneActiveAddedLabels : Finset (β ⊕ κ) :=
  oldOutside.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ oldInside.map ⟨Sum.inr, Sum.inr_injective⟩

local notation "T" => oneActiveAddedLabels β κ oldOutside oldInside

theorem oneActiveAddedLabels_mem_image_inside (f : κ → ι) (i : ι) :
    Sum.inr i ∈ (T).image (extAssign f) ↔ i ∈ oldInside.image f := by
  constructor
  · rintro hi
    obtain ⟨b | c, hc, he⟩ := Finset.mem_image.mp hi
    · simp [oneActiveExtendAssignment] at he
    · have hm : c ∈ oldInside := by
        simpa [oneActiveAddedLabels, Finset.mem_map] using hc
      exact Finset.mem_image.mpr ⟨c, hm, Sum.inr_injective he⟩
  · rintro hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_image.mpr
    refine ⟨Sum.inr c, ?_, rfl⟩
    simp [oneActiveAddedLabels, Finset.mem_map, hc]

omit [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq κ] in
theorem exists_oneActiveExtendAssignment_eq (f : (β ⊕ κ) → (α ⊕ ι)) (hf : f ∈ F) :
    ∃ g : κ → ι, extAssign g = f := by
  rw [oneActiveFamily_eq_fixedInside] at hf
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hf
  exact ⟨g, rfl⟩

local notation "L" i:max => filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) 1
    (Singleton.singleton (Sum.inr i) : Finset (α ⊕ ι)) T F

private theorem mem_filtered_inside_iff (i : ι) (a : A) :
    a ∈ L i ↔ ∀ f : κ → ι, i ∉ oldInside.image f →
      eraseHorizontal K (α ⊕ ι) {Sum.inr i} (restrict K (α ⊕ ι) (β ⊕ κ) (extAssign f) a) = 0 := by
  rw [filteredArrangementIdeal, Ideal.mem_iInf]
  constructor
  · intro ha f hf
    have hm : Sum.inr i ∉ (T).image (extAssign f) := (oneActiveAddedLabels_mem_image_inside α ι β κ h oldOutside oldInside f i).not.mpr hf
    let c₀ : ArrangementSection (α ⊕ ι) (β ⊕ κ) 1 {Sum.inr i} T :=
      ⟨(extAssign f, {Sum.inr i}), by simp [hm]⟩
    exact ha ⟨c₀, oneActiveExtendAssignment_mem α ι β κ h f⟩
  · intro ha c
    have hCut : c.val.val.2 = {Sum.inr i} :=
      Finset.eq_of_subset_of_card_le c.val.property.1 (by simpa using c.val.property.2.2)
    obtain ⟨f, hf⟩ := exists_oneActiveExtendAssignment_eq α ι β κ h c.val.val.1 c.property
    have hm : Sum.inr i ∉ (T).image c.val.val.1 := fun hm ↦
      Finset.disjoint_left.mp c.val.property.2.1 (hCut.symm ▸ Finset.mem_singleton_self _) hm
    have hn : i ∉ oldInside.image f :=
      (oneActiveAddedLabels_mem_image_inside α ι β κ h oldOutside oldInside f i).not.mp (hf ▸ hm)
    change eraseHorizontal K (α ⊕ ι) c.val.val.2
      (restrict K (α ⊕ ι) (β ⊕ κ) c.val.val.1 a) = 0
    rw [hCut, ← hf]
    exact ha f hn

omit [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq κ] in
theorem sectionEval_familyQuotient (f : κ → ι) (a : A) :
    oneActiveSectionEval K α ι β κ h f (q a) =
      restrict K (α ⊕ ι) (β ⊕ κ) (extAssign f) a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

omit [DecidableEq β] [DecidableEq κ] in
private theorem cutEval_split (i : ι) (f : κ → ι) (a : A) :
    outsideOrderedPolynomialEquiv K α ι
      (eraseHorizontal K (α ⊕ ι) {Sum.inr i} (restrict K (α ⊕ ι) (β ⊕ κ) (extAssign f) a)) =
      MvPolynomial.map ((eraseHorizontal K ι {i}).comp (restrict K ι κ f)).toRingHom (e (q a)) := by
  rw [← sectionEval_familyQuotient K α ι β κ h f a, outsideOrderedPolynomialEquiv_erase_inside,
    outsideOrderedPolynomialEquiv_oneActiveSectionEval, MvPolynomial.map_map]
  rfl

/-- In a component with one active block, if the original coordinate being cut
lies inside it, the remaining ideal imposes exactly the cluster's own
one-original-label arrangement on the coefficients. -/
theorem oneActiveFilteredArrangement_map_inside (i : ι) :
    (((L i).map (q).toRingHom).map (e).toRingHom) =
      (arrangementIdeal K ι κ 1 {i} oldInside).map (C : W →+* P) := by
  let π := (e).toRingHom.comp (q).toRingHom
  have hSurj : Function.Surjective π := (e).surjective.comp
    (assignmentFamilyQuotientMap_surjective K (α ⊕ ι) (β ⊕ κ) F)
  have hKer : RingHom.ker π ≤ L i := by
    intro a ha
    have hz : (e) (q a) = 0 := ha
    have hq : q a = 0 := (e).injective (hz.trans ((e).map_zero).symm)
    apply (mem_filtered_inside_iff K α ι β κ h oldOutside oldInside i a).mpr
    intro f _
    rw [← sectionEval_familyQuotient K α ι β κ h f a, hq, map_zero, map_zero]
  rw [Ideal.map_map]
  change (L i).map π = _
  apply Ideal.comap_injective_of_surjective π hSurj
  rw [Ideal.comap_map_of_surjective π hSurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hKer]
  ext a
  change a ∈ L i ↔ (e) (q a) ∈ (arrangementIdeal K ι κ 1 {i} oldInside).map (C : W →+* P)
  rw [mem_filtered_inside_iff, mem_polynomialCoefficientIdeal_iff]
  simp only [mem_singleOriginal_arrangement_iff K ι κ i oldInside, ← ker_eraseHorizontal]
  constructor
  · intro ha d f hf
    have h0 := ha f hf
    have hMap : MvPolynomial.map ((eraseHorizontal K ι {i}).comp (restrict K ι κ f)).toRingHom
        ((e) (q a)) = 0 := by
      rw [← cutEval_split K α ι β κ h, h0, map_zero]
    have hd := congrArg (fun p : MvPolynomial (α × Bool) (OrderedRing K ι) ↦ p.coeff d) hMap
    rwa [coeff_map, AddMonoidAlgebra.coeff_zero] at hd
  · intro ha f hf
    apply (outsideOrderedPolynomialEquiv K α ι).injective
    rw [map_zero, cutEval_split K α ι β κ h]
    apply MvPolynomial.ext
    intro d
    rw [coeff_map, AddMonoidAlgebra.coeff_zero]
    exact ha d f hf

theorem mem_image_outside_iff (f : κ → ι) (i : α) :
    Sum.inl i ∈ (T).image (extAssign f) ↔ i ∈ oldOutside.image h := by
  constructor
  · rintro hi
    obtain ⟨b | c, hc, he⟩ := Finset.mem_image.mp hi
    · have hm : b ∈ oldOutside := by
        simpa [oneActiveAddedLabels, Finset.mem_map] using hc
      exact Finset.mem_image.mpr ⟨b, hm, Sum.inl_injective he⟩
    · simp [oneActiveExtendAssignment] at he
  · rintro hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_image.mpr
    refine ⟨Sum.inl b, ?_, rfl⟩
    simp [oneActiveAddedLabels, Finset.mem_map, hb]

local notation "Lout" i:max => filteredArrangementIdeal K (α ⊕ ι) (β ⊕ κ) 1
    (Singleton.singleton (Sum.inl i) : Finset (α ⊕ ι)) T F

private theorem mem_filtered_outside_iff (i : α) (a : A) :
    a ∈ Lout i ↔ (i ∉ oldOutside.image h →
      ∀ f : F, eraseHorizontal K (α ⊕ ι) {Sum.inl i} (restrict K (α ⊕ ι) (β ⊕ κ) f.val a) = 0) := by
  rw [filteredArrangementIdeal, Ideal.mem_iInf]
  constructor
  · intro ha hi f
    obtain ⟨g, hg⟩ := exists_oneActiveExtendAssignment_eq α ι β κ h f.val f.property
    have hm : Sum.inl i ∉ (T).image f.val := by
      rw [← hg]
      exact (mem_image_outside_iff α ι β κ h oldOutside oldInside g i).not.mpr hi
    let c₀ : ArrangementSection (α ⊕ ι) (β ⊕ κ) 1 {Sum.inl i} T :=
      ⟨(f.val, {Sum.inl i}), by simp [hm]⟩
    exact ha ⟨c₀, f.property⟩
  · intro ha c
    have hCut : c.val.val.2 = {Sum.inl i} :=
      Finset.eq_of_subset_of_card_le c.val.property.1 (by simpa using c.val.property.2.2)
    have hm : Sum.inl i ∉ (T).image c.val.val.1 := fun hm ↦
      Finset.disjoint_left.mp c.val.property.2.1 (hCut.symm ▸ Finset.mem_singleton_self _) hm
    obtain ⟨g, hg⟩ := exists_oneActiveExtendAssignment_eq α ι β κ h c.val.val.1 c.property
    have hNot : i ∉ oldOutside.image h := by
      rw [← hg] at hm
      exact (mem_image_outside_iff α ι β κ h oldOutside oldInside g i).not.mp hm
    change eraseHorizontal K (α ⊕ ι) c.val.val.2
      (restrict K (α ⊕ ι) (β ⊕ κ) c.val.val.1 a) = 0
    rw [hCut]
    exact ha hNot ⟨_, c.property⟩

/-- If the available original label lies outside the active block, its cut is
either empty in this component or the principal ideal of the free coordinate. -/
theorem oneActiveFilteredArrangement_map_outside (i : α) :
    (((Lout i).map (q).toRingHom).map (e).toRingHom) =
      if i ∈ oldOutside.image h then ⊤ else Ideal.span ({X (i, false)} : Set P) := by
  by_cases hi : i ∈ oldOutside.image h
  · rw [ite_eq_left hi]
    have hTop : (Lout i) = ⊤ := top_unique fun a _ ↦
      (mem_filtered_outside_iff K α ι β κ h oldOutside oldInside i a).mpr
        (fun hn ↦ (hn hi).elim)
    rw [hTop, Ideal.map_top, Ideal.map_top]
  · rw [ite_eq_right hi]
    let v : (α ⊕ ι) ⊕ (β ⊕ κ) := Sum.inl (Sum.inl i)
    let y := assignmentFamilyHorizontalCoordinate K (α ⊕ ι) (β ⊕ κ) F v
    have hker : RingHom.ker (q).toRingHom ≤ Lout i := by
      intro a ha
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hm : p ∈ assignmentFamilyRelations K (α ⊕ ι) (β ⊕ κ) F :=
        Ideal.Quotient.eq_zero_iff_mem.mp ha
      apply (mem_filtered_outside_iff K α ι β κ h oldOutside oldInside i _).mpr
      intro _ f
      rw [restrict_mk, (mem_assignmentFamilyRelations_iff K (α ⊕ ι) (β ⊕ κ) F p).mp hm f, map_zero]
    have hPrincipal : ((Lout i).map (q).toRingHom) = Ideal.span {y} := by
      let q₀ := (q).toRingHom
      have hSurj : Function.Surjective q₀ := assignmentFamilyQuotientMap_surjective K (α ⊕ ι) (β ⊕ κ) F
      apply Ideal.comap_injective_of_surjective q₀ hSurj
      rw [Ideal.comap_map_of_surjective q₀ hSurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
      ext a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [mem_filtered_outside_iff]
      change (i ∉ oldOutside.image h → ∀ f : F, eraseHorizontal K (α ⊕ ι) {Sum.inl i}
        (sectionEval K (α ⊕ ι) (β ⊕ κ) f.val p) = 0) ↔
        p ∈ (Ideal.span {y}).comap (Ideal.Quotient.mk (assignmentFamilyRelations K (α ⊕ ι) (β ⊕ κ) F))
      rw [comap_assignmentFamilyHorizontalPrincipal, horizontalCoordinateIdeal_eq_iInf_sectionErase]
      constructor
      · intro hl
        apply Ideal.mem_iInf.mpr
        exact hl hi
      · intro hp _
        exact Ideal.mem_iInf.mp hp
    rw [hPrincipal, Ideal.map_span, Set.image_singleton]
    have he : (e) y = X (i, false) := oneActivePolynomialEquiv_X_outside K α ι β κ h i false
    exact congrArg (fun p : P ↦ Ideal.span ({p} : Set P)) he

omit [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq κ] in
/-- A subfamily in the active cluster cuts out exactly the extension of its own
assignment-family ideal to the polynomial ring of outside coordinates. -/
theorem oneActiveAssignmentFamilyIdeal_map (s : Set (κ → ι)) :
    (((assignmentFamilyIdeal K (α ⊕ ι) (β ⊕ κ) ((oneActiveExtendAssignment α ι β κ h) '' s)).map
      (q).toRingHom).map (e).toRingHom) =
    (assignmentFamilyIdeal K ι κ s).map (C : W →+* P) := by
  let π := (e).toRingHom.comp (q).toRingHom
  let F' := (oneActiveExtendAssignment α ι β κ h) '' s
  let I₀ := assignmentFamilyIdeal K (α ⊕ ι) (β ⊕ κ) F'
  have hSurj : Function.Surjective π := (e).surjective.comp
    (assignmentFamilyQuotientMap_surjective K (α ⊕ ι) (β ⊕ κ) F)
  have hKer : RingHom.ker π ≤ I₀ := by
    intro a ha
    have hz : (e) (q a) = 0 := ha
    have hq : q a = 0 := (e).injective (hz.trans ((e).map_zero).symm)
    apply Ideal.mem_iInf.mpr
    rintro ⟨_, f, hf, rfl⟩
    change restrict K (α ⊕ ι) (β ⊕ κ) (extAssign f) a = 0
    rw [← sectionEval_familyQuotient K α ι β κ h f a, hq, map_zero]
  rw [Ideal.map_map]
  change I₀.map π = _
  apply Ideal.comap_injective_of_surjective π hSurj
  rw [Ideal.comap_map_of_surjective π hSurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hKer]
  ext a
  change a ∈ I₀ ↔ (e) (q a) ∈ (assignmentFamilyIdeal K ι κ s).map (C : W →+* P)
  rw [mem_polynomialCoefficientIdeal_iff]
  have hr (f : κ → ι) : outsideOrderedPolynomialEquiv K α ι
      (restrict K (α ⊕ ι) (β ⊕ κ) (extAssign f) a) =
      MvPolynomial.map (restrict K ι κ f).toRingHom ((e) (q a)) := by
    rw [← sectionEval_familyQuotient K α ι β κ h f a, outsideOrderedPolynomialEquiv_oneActiveSectionEval]
  constructor
  · intro ha d
    apply Ideal.mem_iInf.mpr
    intro f
    have hz : restrict K (α ⊕ ι) (β ⊕ κ) (extAssign f.val) a = 0 :=
      Ideal.mem_iInf.mp ha ⟨_, ⟨f.val, f.property, rfl⟩⟩
    have hm := hr f.val
    rw [hz, map_zero] at hm
    have hc := congrArg (fun p : MvPolynomial (α × Bool) (OrderedRing K ι) ↦ p.coeff d) hm.symm
    rwa [coeff_map, AddMonoidAlgebra.coeff_zero] at hc
  · intro ha
    apply Ideal.mem_iInf.mpr
    rintro ⟨_, f, hf, rfl⟩
    change restrict K (α ⊕ ι) (β ⊕ κ) (extAssign f) a = 0
    apply (outsideOrderedPolynomialEquiv K α ι).injective
    rw [hr, map_zero]
    apply MvPolynomial.ext
    intro d
    rw [coeff_map, AddMonoidAlgebra.coeff_zero]
    exact Ideal.mem_iInf.mp (ha d) ⟨f, hf⟩

end QtSelection.Geometry.Polygraph
