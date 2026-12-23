import QtSelection.Geometry.Polygraph.ArrangementTorsionFree
import QtSelection.Algebra.RadicalFiniteIntersection
import QtSelection.Geometry.Polygraph.MiddlePrefixIdealImage
import QtSelection.Geometry.Polygraph.OneCollisionSpecialComparison
import QtSelection.Geometry.Polygraph.OneCollisionVerticalOpen
import QtSelection.Geometry.Polygraph.ProjectiveSubmoduleDescent

/-!
# Descending the comparison of the two middle prefix kernels

The two kernels in Haiman's §4.10.7 are embedded in the same component
ring. Equality of the sums of their defining ideals after localization
gives the denominator tests for equality of the embedded projective modules.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

section Descent

set_option quotPrecheck false
set_option hygiene false
local notation "Q" => (A ⧸ J)
local notation "q" => Ideal.Quotient.mk J
local notation "I'" => (Submodule.restrictScalars R (I.map q) : Submodule R Q)
local notation "L'" => (Submodule.restrictScalars R (L.map q) : Submodule R Q)
set_option hygiene true

variable {R A : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing A] [Algebra R A]

variable (J I L : Ideal A)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
private theorem idealImage_clears_of_localized_sup_eq
    (D : Submonoid R)
    (hLoc : (I ⊔ J).map (algebraMap A (Localization (Algebra.algebraMapSubmonoid A D))) =
      (L ⊔ J).map (algebraMap A (Localization (Algebra.algebraMapSubmonoid A D))))
    {x : Q} (hx : x ∈ I') : ∃ d ∈ D, d • x ∈ L' := by
  let T := Localization (Algebra.algebraMapSubmonoid A D)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hI : q a ∈ I.map q := hx
  have hker : Ideal.comap q ⊥ = J := Ideal.mk_ker
  change a ∈ (I.map q).comap q at hI
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker] at hI
  have ha := Ideal.mem_map_of_mem (algebraMap A T) hI
  rw [hLoc] at ha
  obtain ⟨m, ⟨d, hd, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Algebra.algebraMapSubmonoid A D) T (L ⊔ J) a).mp ha
  refine ⟨d, hd, ?_⟩
  change d • q a ∈ L.map q
  have hs : q (d • a) = d • q a := map_smul (Ideal.Quotient.mkₐ R J) d a
  rw [← hs, Algebra.smul_def]
  have hL : (L.map q).comap q = L ⊔ J := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker]
  change algebraMap R A d * a ∈ (L.map q).comap q
  rwa [hL]

/-- Equality of localized sums descends to equality of the images in a
torsion-free component ring, provided both images are projective. -/
theorem idealImages_eq_of_localizedSup_eq [Module.IsTorsionFree R Q]
    [Module.Projective R I'] [Module.Projective R L']
    (hLoc : ∀ p : R, p = 0 ∨ Prime p → ∃ D : Submonoid R, (∀ d ∈ D, ¬ p ∣ d) ∧
      (I ⊔ J).map (algebraMap A (Localization (Algebra.algebraMapSubmonoid A D))) =
      (L ⊔ J).map (algebraMap A (Localization (Algebra.algebraMapSubmonoid A D)))) :
    I' = L' := by
  have hClears (p : R) (hp : p = 0 ∨ Prime p) (x : Q) :
      (x ∈ I' → ∃ d : R, ¬ p ∣ d ∧ d • x ∈ L') ∧
      (x ∈ L' → ∃ d : R, ¬ p ∣ d ∧ d • x ∈ I') := by
    obtain ⟨D, hUnit, hEq⟩ := hLoc p hp
    constructor
    · intro hx
      obtain ⟨d, hd, hm⟩ := idealImage_clears_of_localized_sup_eq J I L D hEq hx
      exact ⟨d, hUnit d hd, hm⟩
    · intro hx
      obtain ⟨d, hd, hm⟩ := idealImage_clears_of_localized_sup_eq J L I D hEq.symm hx
      exact ⟨d, hUnit d hd, hm⟩
  exact projectiveSubmodules_eq_of_clears_away_from_primes I' L'
    (fun x ↦ by simpa only [zero_dvd_iff] using hClears 0 (Or.inl rfl) x)
    (fun p hp ↦ hClears p (Or.inr hp))

end Descent

section Component

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι

/-- The cut of an assignment family has a torsion-free coordinate ring over
the vertical coefficient ring. -/
theorem assignmentFamilyCutQuotient_isTorsionFree (s : Set (κ → ι)) (c : ι ⊕ κ) :
    Module.IsTorsionFree V (A ⧸ assignmentFamilyCutIdeal K ι κ s c) := by
  let f : s → ((κ → ι) × Finset ι) := fun j ↦
    (j.val, {sectionHorizontalLabel ι κ j.val c})
  have h : assignmentFamilyCutIdeal K ι κ s c = coordinateSectionFamilyIdeal K ι κ f := by
    ext a
    rw [mem_assignmentFamilyCutIdeal_iff, coordinateSectionFamilyIdeal, Ideal.mem_iInf]
    rfl
  rw [h]
  exact coordinateSectionFamilyQuotient_isTorsionFree K ι κ f

end Component

section ReducedRestriction

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Membership in a reduced quotient ideal is tested on any representative. -/
theorem quotient_mk_mem_radicalSup_image_iff (I L : Ideal A) (a : A) :
    Ideal.Quotient.mk L a ∈ (I ⊔ L).radical.map (Ideal.Quotient.mk L) ↔ a ∈ (I ⊔ L).radical := by
  let q := Ideal.Quotient.mk L
  change a ∈ ((I ⊔ L).radical.map q).comap q ↔ _
  have hker : Ideal.comap q ⊥ = L := Ideal.mk_ker
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker,
    sup_eq_left.mpr ((le_sup_right : L ≤ I ⊔ L).trans Ideal.le_radical)]

private theorem radical_sup_inf (B I L : Ideal A) :
    (B ⊔ (I ⊓ L)).radical = (B ⊔ I).radical ⊓ (B ⊔ L).radical := by
  have h := QtSelection.Algebra.radical_iInf_sup_of_finite (fun b : Bool ↦ if b then I else L) B
  simpa only [iInf_bool_eq, Bool.false_eq_true, ite_false, ite_true, inf_comm, sup_comm] using h

/-- Membership in the reduced extension of an ideal on a union, for a
function vanishing on one component, is detected on the other component. -/
theorem quotientInfImageEquivOfEq_mem_radicalSup_image (I L J B : Ideal A) (hJ : J = I ⊓ L)
    (x : Submodule.restrictScalars R (Ideal.map (Ideal.Quotient.mk J) I)) :
    x.val ∈ (B ⊔ J).radical.map (Ideal.Quotient.mk J) ↔
      (quotientInfImageEquivOfEq R A I L J hJ x).val ∈
        (B ⊔ L).radical.map (Ideal.Quotient.mk L) := by
  have hx : x.val ∈ I.map (Ideal.Quotient.mk J) := x.property
  obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective).mp hx
  rw [quotientInfImageEquivOfEq_val, ← he, Ideal.Quotient.factorₐ_apply_mk,
    quotient_mk_mem_radicalSup_image_iff, quotient_mk_mem_radicalSup_image_iff, hJ,
    radical_sup_inf, Ideal.mem_inf, and_iff_right (Ideal.le_radical ((le_sup_right : I ≤ B ⊔ I) ha))]

end ReducedRestriction

section MiddlePrefix

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [LinearOrder ι]
  [Finite κ] [DecidableEq κ]
variable (i : ι) (earlier : Finset κ) (t : κ)

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "I₀" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 (Singleton.singleton i : Finset ι) (insert t earlier)
local notation "Z₀" => middlePrefixNewComponentIdeal K ι κ i earlier t
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ i earlier t
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t
local notation "I'" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk Z₀) I₁))
local notation "L'" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk Z₀) Zsmall))
local notation "J" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk I₀) I₁))
local notation "J'" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk Zlarge) Zsmall))

/-- The embedded middle prefix kernel and the embedded nested special
kernel agree globally once both kernels are projective. -/
theorem middlePrefixImages_eq (hPair : ∃ l r : ι, l < r) (ht : t ∉ earlier)
    [Module.Projective V J] [Module.Projective V J'] : I' = L' := by
  let : Module.IsTorsionFree V (A ⧸ Z₀) :=
    assignmentFamilyCutQuotient_isTorsionFree K ι κ _ _
  let : Module.Projective V I' := Module.Projective.of_equiv' (middlePrefixIdealToNewComponent K ι κ i earlier t)
  let : Module.Projective V L' := Module.Projective.of_equiv' (middlePrefixSpecialIdealToNewComponent K ι κ i earlier t)
  apply idealImages_eq_of_localizedSup_eq Z₀ I₁ Zsmall
  intro p hp
  obtain ⟨l, r, hlr, hUnit⟩ := exists_oneCollision_verticalOpen_not_dvd K ι hPair hp
  let D := Submonoid.powers (verticalOpenDenominator K ι (some (l, r)))
  let E := orderedVerticalSubmonoid K ι D
  let S := Localization E
  have h := oneCollisionSpecialComparison K ι κ _ (splitOriginalPair l r hlr.ne) S E
    (splitOriginalPair_verticalGroupsSeparated_onOpen K l r hlr S) i earlier t ht
  change (Z₀ ⊔ Zsmall).map (familyTensorInclude K ι κ S) =
    (Z₀ ⊔ I₁).map (familyTensorInclude K ι κ S) at h
  refine ⟨D, hUnit, ?_⟩
  have hMap := congrArg (Ideal.map (orderedVerticalLocalizationEquiv K ι κ S D).toRingHom) h.symm
  simpa only [orderedVerticalLocalizationEquiv_map_ideal, sup_comm] using hMap

/-- Restriction to the common new components gives the global comparison
between the two kernels in the middle prefix step. -/
def middlePrefixKernelEquiv (hPair : ∃ l r : ι, l < r) (ht : t ∉ earlier)
    [Module.Projective V J] [Module.Projective V J'] : J ≃ₗ[V] J' :=
  ((middlePrefixIdealToNewComponent K ι κ i earlier t).trans
    (LinearEquiv.ofEq _ _ (middlePrefixImages_eq K ι κ i earlier t hPair ht))).trans
    (middlePrefixSpecialIdealToNewComponent K ι κ i earlier t).symm

/-- The kernel comparison preserves the reduced extension of every cut
coming from the common ambient polygraph. -/
theorem middlePrefixKernelEquiv_mem_radicalSup_image (hPair : ∃ l r : ι, l < r) (ht : t ∉ earlier)
    [Module.Projective V J] [Module.Projective V J'] (B : Ideal A) (x : J) :
    x.val ∈ (B ⊔ I₀).radical.map (Ideal.Quotient.mk I₀) ↔
      (middlePrefixKernelEquiv K ι κ i earlier t hPair ht x).val ∈
        (B ⊔ Zlarge).radical.map (Ideal.Quotient.mk Zlarge) := by
  let e := middlePrefixKernelEquiv K ι κ i earlier t hPair ht
  let f := middlePrefixIdealToNewComponent K ι κ i earlier t
  let g := middlePrefixSpecialIdealToNewComponent K ι κ i earlier t
  have h₁ : x.val ∈ (B ⊔ I₀).radical.map (Ideal.Quotient.mk I₀) ↔
      (f x).val ∈ (B ⊔ Z₀).radical.map (Ideal.Quotient.mk Z₀) :=
    quotientInfImageEquivOfEq_mem_radicalSup_image (R := V) I₁ Z₀ I₀ B
      (earlierPrefix_arrangementIdeal_eq_inf K ι κ i earlier t) x
  have h₂ : (e x).val ∈ (B ⊔ Zlarge).radical.map (Ideal.Quotient.mk Zlarge) ↔
      (g (e x)).val ∈ (B ⊔ Z₀).radical.map (Ideal.Quotient.mk Z₀) :=
    quotientInfImageEquivOfEq_mem_radicalSup_image (R := V) Zsmall Z₀ Zlarge B
      (largerSpecialIdeal_eq_inf K ι κ i earlier t) (e x)
  have he : (g (e x)).val = (f x).val := by
    change (g (g.symm ((LinearEquiv.ofEq _ _ (middlePrefixImages_eq K ι κ i earlier t hPair ht)) (f x)))).val = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]
  rw [he] at h₂
  exact h₁.trans h₂.symm

end MiddlePrefix

end QtSelection.Geometry.Polygraph
