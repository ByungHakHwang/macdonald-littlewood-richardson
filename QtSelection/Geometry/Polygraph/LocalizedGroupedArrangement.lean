import QtSelection.Geometry.Polygraph.GroupedIdealProjection
import QtSelection.Geometry.Polygraph.LocalizedCoordinateCuts
import Mathlib.RingTheory.Flat.Localization

/-!
# Arrangement ideals on the partially separated components
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

private theorem map_isRadical_localization {W Z : Type*} [CommRing W] [CommRing Z] [Algebra W Z]
    (d : Submonoid W) [IsLocalization d Z] (L : Ideal W) (hL : L.IsRadical) :
    (L.map (algebraMap W Z)).IsRadical := by
  have hh := congrArg (Ideal.map (algebraMap W Z)) hL.radical
  rw [IsLocalization.map_radical d Z] at hh
  exact fun x hx ↦ hh ▸ hx

private theorem map_isRadical_tensor_localization {R₀ R₁ S₀ : Type*}
    [CommRing R₀] [CommRing R₁] [CommRing S₀] [Algebra R₀ R₁] [Algebra R₀ S₀]
    (D₀ : Submonoid R₀) [IsLocalization D₀ S₀] (L : Ideal R₁) (hL : L.IsRadical) :
    (L.map (Algebra.TensorProduct.includeRight : R₁ →ₐ[R₀] S₀ ⊗[R₀] R₁).toRingHom).IsRadical := by
  let alg : Algebra R₁ (S₀ ⊗[R₀] R₁) := Algebra.TensorProduct.rightAlgebra
  let d := Submonoid.map (algebraMap R₀ R₁) D₀
  let loc : @IsLocalization R₁ _ d (S₀ ⊗[R₀] R₁) _ alg := IsLocalization.tensorRight S₀ D₀
  exact @map_isRadical_localization R₁ (S₀ ⊗[R₀] R₁) _ _ alg d loc L hL

set_option quotPrecheck false
set_option hygiene false
local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "U" => S ⊗[B] A
local notation "u" => familyTensorInclude R ι κ S
local notation "J" => groupedAssignmentIdeal R ι κ S group
local notation "family" g:max => Set.ofPred (fun f : κ → ι ↦ group ∘ f = g)
set_option hygiene true

variable (R : Type*) [CommRing R] (ι κ : Type*) [Finite ι] [Finite κ] [DecidableEq ι]
variable (S : Type*) [CommRing S] [Algebra (OrderedRing R ι) S]
variable (D : Submonoid (OrderedRing R ι)) [hLocalization : IsLocalization D S]
variable {γ : Type*} [Finite γ] (group : ι → γ)

local instance groupedArrangementTensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing

variable (hSeparated : ∀ ⦃i j : ι⦄, group i ≠ group j →
  IsUnit (algebraMap (OrderedRing R ι) S (X (i, true) - X (j, true))))

omit [Finite γ] [DecidableEq ι] in
private theorem grouped_le_localizedCut (f : κ → ι) (T : Finset ι) :
    J (group ∘ f) ≤ localizedSectionCutIdeal R ι κ S f T := by
  have hKer : J (group ∘ f) ≤ RingHom.ker (evaluateSection R ι κ S f).toRingHom :=
    iInf_le (fun z : GroupedAssignments ι κ group (group ∘ f) ↦
      RingHom.ker (evaluateSection R ι κ S z.val).toRingHom) ⟨f, rfl⟩
  exact hKer.trans (Ideal.comap_mono bot_le)

include hSeparated D hLocalization in
/-- In the quotient corresponding to a grouped assignment, only the arrangement
sections with that grouped assignment contribute to its defining ideal. -/
theorem map_arrangementIdeal_groupedQuotient_eq_filtered (m : ℕ) (original : Finset ι)
    (added : Finset κ) (g : κ → γ) :
    ((arrangementIdeal R ι κ m original added).map u).map (Ideal.Quotient.mk (J g)) =
      ((filteredArrangementIdeal R ι κ m original added {f | group ∘ f = g}).map u).map
        (Ideal.Quotient.mk (J g)) := by
  let : Module.Flat B S := IsLocalization.flat S D
  rw [map_arrangementIdeal_eq_iInf_localizedCut R ι κ S D,
    map_filteredArrangementIdeal_eq_iInf_localizedCut R ι κ S D]
  let C := ArrangementSection ι κ m original added
  let F : C → Ideal U := fun c ↦ localizedSectionCutIdeal R ι κ S c.val.1 c.val.2
  let support : C → (κ → γ) := fun c ↦ group ∘ c.val.1
  have hF (c : C) : J (support c) ≤ F c :=
    grouped_le_localizedCut R ι κ S group c.val.1 c.val.2
  have hFull := map_iInf_groupedAssignmentQuotient_supported R ι κ S group hSeparated F support hF g
  have hPart := map_iInf_groupedAssignmentQuotient R ι κ S group hSeparated
    (fun c : {c : C // support c = g} ↦ F c.val) g
  exact hFull.trans hPart.symm

local notation "C" g:max => AssignmentFamilyCoordinateRing R ι κ (family g)

omit [Finite ι] [Finite κ] [DecidableEq ι] [Finite γ] in
/-- Extending ordered coordinates on the chosen assignment-family quotient. -/
def includeGroupedFamily (g : κ → γ) : (C g) →+* (S ⊗[B] (C g)) :=
  (Algebra.TensorProduct.includeRight : (C g) →ₐ[B] (S ⊗[B] (C g))).toRingHom

include hSeparated D hLocalization in
/-- The ideal on the localized grouped component is the base change of the
filtered arrangement ideal on its actual unlocalized assignment family. -/
theorem map_arrangementIdeal_groupedFamily_eq_filtered (m : ℕ) (original : Finset ι)
    (added : Finset κ) (g : κ → γ) :
    (((arrangementIdeal R ι κ m original added).map u).map (Ideal.Quotient.mk (J g))).map
      (groupedAssignmentQuotientEquiv R ι κ S D group g).toRingHom =
    (((filteredArrangementIdeal R ι κ m original added (family g))).map
      (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom).map
        (includeGroupedFamily R ι κ S group g) := by
  rw [map_arrangementIdeal_groupedQuotient_eq_filtered R ι κ S D group hSeparated]
  let p := Ideal.Quotient.mk (J g)
  let e := groupedAssignmentQuotientEquiv R ι κ S D group g
  let i := includeGroupedFamily R ι κ S group g
  let f := (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom
  let L := filteredArrangementIdeal R ι κ m original added (family g)
  have hComp : (e.toRingHom.comp p).comp u = i.comp f := by
    apply RingHom.ext
    intro a
    change e (Ideal.Quotient.mk (J g) ((1 : S) ⊗ₜ[B] a)) =
      (1 : S) ⊗ₜ[B] assignmentFamilyQuotientMap R ι κ (family g) a
    rw [groupedAssignmentQuotientEquiv_mk, baseChangedAssignmentFamilyQuotientMap_tmul]
  change ((L.map u).map p).map e.toRingHom = (L.map f).map i
  rw [Ideal.map_map, Ideal.map_map, Ideal.map_map, hComp]

private def groupedFilteredCut (m : ℕ) (original : Finset ι) (added : Finset κ) (a : A) (g : κ → γ) :
    Ideal (C g) :=
  ((filteredArrangementIdeal R ι κ m original added (family g)).map
    (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom) ⊔
      Ideal.span {assignmentFamilyQuotientMap R ι κ (family g) a}

include hSeparated D hLocalization in
private theorem map_groupedLocalizedCut (m : ℕ) (original : Finset ι) (added : Finset κ)
    (a : A) (g : κ → γ) :
    ((((arrangementIdeal R ι κ m original added) ⊔ Ideal.span {a}).map u).map
      (Ideal.Quotient.mk (J g))).map (groupedAssignmentQuotientEquiv R ι κ S D group g).toRingHom =
    (groupedFilteredCut R ι κ group m original added a g).map (includeGroupedFamily R ι κ S group g) := by
  let e := groupedAssignmentQuotientEquiv R ι κ S D group g
  have hElem : e.toRingHom (Ideal.Quotient.mk (J g) (u a)) =
      (includeGroupedFamily R ι κ S group g) (assignmentFamilyQuotientMap R ι κ (family g) a) := by
    change e (Ideal.Quotient.mk (J g) ((1 : S) ⊗ₜ[B] a)) =
      (1 : S) ⊗ₜ[B] assignmentFamilyQuotientMap R ι κ (family g) a
    rw [groupedAssignmentQuotientEquiv_mk, baseChangedAssignmentFamilyQuotientMap_tmul]
  change ((((arrangementIdeal R ι κ m original added) ⊔ Ideal.span {a}).map u).map
    (Ideal.Quotient.mk (J g))).map e.toRingHom = _
  rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_sup,
    map_arrangementIdeal_groupedFamily_eq_filtered R ι κ S D group hSeparated]
  simp only [groupedFilteredCut, Ideal.map_sup, Ideal.map_span, Set.image_singleton, hElem]

omit [Finite ι] [Finite κ] [DecidableEq ι] [Finite γ] in
include D hLocalization in
private theorem groupedFamily_map_isRadical (g : κ → γ) (L : Ideal (C g)) (hL : L.IsRadical) :
    (L.map (includeGroupedFamily R ι κ S group g)).IsRadical := by
  let W := C g
  change (L.map (Algebra.TensorProduct.includeRight : W →ₐ[B] S ⊗[B] W).toRingHom).IsRadical
  exact map_isRadical_tensor_localization (R₀ := B) (R₁ := W) (S₀ := S) D L hL

private theorem isRadical_of_ideal_map_equiv {W Z : Type*} [CommRing W] [CommRing Z]
    (e : W ≃+* Z) (L : Ideal W) (M : Ideal Z) (hMap : L.map e.toRingHom = M) (hM : M.IsRadical) :
    L.IsRadical := by
  have h := (hMap.symm ▸ hM : (L.map e.toRingHom).IsRadical).comap e.toRingHom
  rwa [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at h

include hSeparated D hLocalization in
private theorem groupedComponent_radical (m : ℕ) (original : Finset ι) (added : Finset κ) (a : A)
    (g : κ → γ) (h : (groupedFilteredCut R ι κ group m original added a g).IsRadical) :
    ((((arrangementIdeal R ι κ m original added) ⊔ Ideal.span {a}).map u).map
      (Ideal.Quotient.mk (J g))).IsRadical := by
  let W := U ⧸ J g
  let W' := S ⊗[B] (C g)
  let wRing : CommRing W := inferInstanceAs (CommRing (U ⧸ J g))
  let wRing' : CommRing W' := Algebra.TensorProduct.instCommRing
  let e : W ≃+* W' := (groupedAssignmentQuotientEquiv R ι κ S D group g).toRingEquiv
  let I : Ideal W := (((arrangementIdeal R ι κ m original added) ⊔ Ideal.span {a}).map u).map
    (Ideal.Quotient.mk (J g))
  let L : Ideal W' :=
    (groupedFilteredCut R ι κ group m original added a g).map (includeGroupedFamily R ι κ S group g)
  have hMap : I.map e.toRingHom = L := map_groupedLocalizedCut R ι κ S D group hSeparated m original added a g
  have hLoc : L.IsRadical := groupedFamily_map_isRadical R ι κ S D group g _ h
  have hBound (M : Ideal W) (N : Ideal W') (hm : M.map e.toRingHom = N) (hn : N.IsRadical) : M.IsRadical :=
    @isRadical_of_ideal_map_equiv W W' wRing wRing' e M N hm hn
  exact hBound I L hMap hLoc

include hSeparated D hLocalization in
/-- It suffices to prove reducedness of the filtered arrangement and the same
additional equation on each unlocalized assignment-family coordinate ring. -/
theorem localized_arrangementIdeal_sup_single_isRadical_of_grouped (m : ℕ)
    (original : Finset ι) (added : Finset κ) (a : A)
    (h : ∀ g : κ → γ, (((filteredArrangementIdeal R ι κ m original added (family g)).map
      (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom) ⊔
      Ideal.span {assignmentFamilyQuotientMap R ι κ (family g) a}).IsRadical) :
    (((arrangementIdeal R ι κ m original added) ⊔ Ideal.span {a}).map u).IsRadical := by
  let : Module.Flat B S := IsLocalization.flat S D
  apply isRadical_of_groupedAssignmentQuotients R ι κ S group hSeparated
  intro g
  have hCut : (groupedFilteredCut R ι κ group m original added a g).IsRadical := h g
  exact groupedComponent_radical R ι κ S D group hSeparated m original added a g hCut

include hSeparated D hLocalization in
/-- A sum of arrangement ideals is radical after localization whenever the two
filtered ideals have a radical sum on every unlocalized grouped component. -/
theorem localized_arrangementIdeal_sup_isRadical_of_grouped (m₁ m₂ : ℕ)
    (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)
    (h : ∀ g : κ → γ,
      (((filteredArrangementIdeal R ι κ m₁ original₁ added₁ (family g)) ⊔
          (filteredArrangementIdeal R ι κ m₂ original₂ added₂ (family g))).map
        (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom).IsRadical) :
    (((arrangementIdeal R ι κ m₁ original₁ added₁) ⊔
        (arrangementIdeal R ι κ m₂ original₂ added₂)).map u).IsRadical := by
  let : Module.Flat B S := IsLocalization.flat S D
  apply isRadical_of_groupedAssignmentQuotients R ι κ S group hSeparated
  intro g
  let W := U ⧸ J g
  let W' := S ⊗[B] (C g)
  let wRing : CommRing W := inferInstanceAs (CommRing (U ⧸ J g))
  let wRing' : CommRing W' := Algebra.TensorProduct.instCommRing
  let e : W ≃+* W' := (groupedAssignmentQuotientEquiv R ι κ S D group g).toRingEquiv
  let I : Ideal W := (((arrangementIdeal R ι κ m₁ original₁ added₁) ⊔
    (arrangementIdeal R ι κ m₂ original₂ added₂)).map u).map (Ideal.Quotient.mk (J g))
  let L : Ideal (C g) := ((filteredArrangementIdeal R ι κ m₁ original₁ added₁ (family g)) ⊔
    (filteredArrangementIdeal R ι κ m₂ original₂ added₂ (family g))).map
    (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom
  have hMap : I.map e.toRingHom = L.map (includeGroupedFamily R ι κ S group g) := by
    change (((_ ⊔ _ : Ideal A).map u).map (Ideal.Quotient.mk (J g))).map e.toRingHom =
      ((_ ⊔ _ : Ideal A).map (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom).map
        (includeGroupedFamily R ι κ S group g)
    simp only [Ideal.map_sup, e,
      map_arrangementIdeal_groupedFamily_eq_filtered R ι κ S D group hSeparated]
  exact @isRadical_of_ideal_map_equiv W W' wRing wRing' e I _ hMap
    (groupedFamily_map_isRadical R ι κ S D group g L (h g))

include hSeparated D hLocalization in
/-- Distributivity of a finite intersection and one join descends to the localized
ring from the actual grouped component quotients. -/
theorem localized_arrangementIdeal_iInf_sup_eq_of_grouped
    {η : Type*} [Finite η] (m : η → ℕ) (original : η → Finset ι) (added : η → Finset κ)
    (m₀ : ℕ) (original₀ : Finset ι) (added₀ : Finset κ)
    (h : ∀ g : κ → γ,
      let q := (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom
      let I (i : η) := (filteredArrangementIdeal R ι κ (m i) (original i) (added i) (family g)).map q
      let L := (filteredArrangementIdeal R ι κ m₀ original₀ added₀ (family g)).map q
      (⨅ i, I i) ⊔ L = ⨅ i, I i ⊔ L) :
    let I (i : η) := (arrangementIdeal R ι κ (m i) (original i) (added i)).map u
    let L := (arrangementIdeal R ι κ m₀ original₀ added₀).map u
    (⨅ i, I i) ⊔ L = ⨅ i, I i ⊔ L := by
  let : Module.Flat B S := IsLocalization.flat S D
  let I (i : η) := (arrangementIdeal R ι κ (m i) (original i) (added i)).map u
  let L := (arrangementIdeal R ι κ m₀ original₀ added₀).map u
  change (⨅ i, I i) ⊔ L = ⨅ i, I i ⊔ L
  apply ideal_eq_of_map_groupedAssignmentQuotients R ι κ S group hSeparated
  intro g
  let W := U ⧸ J g
  let W' := S ⊗[B] (C g)
  let p := Ideal.Quotient.mk (J g)
  let E := (groupedAssignmentQuotientEquiv R ι κ S D group g).toRingEquiv
  let q := (assignmentFamilyQuotientMap R ι κ (family g)).toRingHom
  let v := includeGroupedFamily R ι κ S group g
  let I₀ (i : η) := (filteredArrangementIdeal R ι κ (m i) (original i) (added i) (family g)).map q
  let L₀ := (filteredArrangementIdeal R ι κ m₀ original₀ added₀ (family g)).map q
  have hMap (i : η) : ((I i).map p).map E.toRingHom = (I₀ i).map v :=
    map_arrangementIdeal_groupedFamily_eq_filtered R ι κ S D group hSeparated (m i) (original i) (added i) g
  have hL : (L.map p).map E.toRingHom = L₀.map v :=
    map_arrangementIdeal_groupedFamily_eq_filtered R ι κ S D group hSeparated m₀ original₀ added₀ g
  have hEquiv (N : Ideal W) : E.idealComapOrderIso.symm N = N.map E.toRingHom := rfl
  have hInfE (N : η → Ideal W) : (⨅ i, N i).map E.toRingHom = ⨅ i, (N i).map E.toRingHom := by
    simp only [← hEquiv, OrderIso.map_iInf]
  apply E.idealComapOrderIso.symm.injective
  rw [hEquiv, hEquiv]
  simp only [Ideal.map_sup, map_iInf_groupedAssignmentQuotient R ι κ S group hSeparated,
    hInfE]
  change (⨅ i, ((I i).map p).map E.toRingHom) ⊔ (L.map p).map E.toRingHom =
    ⨅ i, ((I i).map p).map E.toRingHom ⊔ (L.map p).map E.toRingHom
  simp only [hMap, hL]
  let ringW' : CommRing W' := Algebra.TensorProduct.instCommRing
  let algW' : Algebra (C g) W' := Algebra.TensorProduct.rightAlgebra
  let M := Submonoid.map (algebraMap B (C g)).toMonoidHom D
  let locW' : @IsLocalization (C g) _ M W' ringW'.toCommSemiring algW' := IsLocalization.tensorRight S D
  have hInfV (N : η → Ideal (C g)) : (⨅ i, N i).map v = ⨅ i, (N i).map v := by
    let : Fintype η := Fintype.ofFinite η
    simp only [← Finset.inf_univ_eq_iInf]
    exact map_finset_inf (@IsLocalization.mapFrameHom (C g) _ M W' ringW'.toCommSemiring algW' locW') _ _
  have he := congrArg (Ideal.map v) (h g)
  change ((⨅ i, I₀ i) ⊔ L₀).map v = (⨅ i, I₀ i ⊔ L₀).map v at he
  simpa only [Ideal.map_sup, hInfV] using he

end QtSelection.Geometry.Polygraph
