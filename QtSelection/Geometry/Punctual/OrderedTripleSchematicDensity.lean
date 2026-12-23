import QtSelection.Geometry.Punctual.OrderedTripleDisjointDensity

/-!
# Schematic density of the disjoint input open in the actual ordered triple
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

noncomputable section

set_option quotPrecheck false
set_option hygiene false
local notation "Z" => orderedUnionTriple K hn hm h
local notation "D" => orderedUnionTripleDisjointInputOpen K hn hm h
local notation "inc" => orderedUnionTripleInclusion K hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

omit [IsAlgClosed K] [Flat (isospectralToHilbert K hn)]
  [Flat (isospectralToHilbert K hm)] [Flat (isospectralToHilbert K h)] in
private theorem exists_orderedUnionTripleQuotientChart
    (V : (Z).Opens) (z : Z) (hz : z ∈ V) :
    ∃ (A : CommRingCat.{u}) (_ : Nontrivial A)
      (c : Spec A ⟶ isospectralTriple K hn hm h), IsOpenImmersion c ∧
      z ∈ Set.range (orderedUnionTripleChartQuotientMap K hn hm h c) ∧
      Set.range (orderedUnionTripleChartQuotientMap K hn hm h c) ⊆ V := by
  obtain ⟨W, hW, he⟩ := (inc).isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  have hzW : inc z ∈ W := by
    change z ∈ inc ⁻¹' W
    rwa [he]
  obtain ⟨A, c, hOpen, ⟨y, hy⟩, hc⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⟨W, hW⟩) hzW
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩
  let : IsOpenImmersion c := hOpen
  let e := orderedUnionTripleChartSpecIso K hn hm h c
  let p := pullback.snd c inc
  have hRange : Set.range p = inc ⁻¹' Set.range c := Scheme.Pullback.range_snd c inc
  have hzRange : z ∈ Set.range p := hRange.symm ▸ ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hzRange
  refine ⟨A, ‹_›, c, hOpen, ⟨e.hom x, ?_⟩, ?_⟩
  · change (e.hom ≫ e.inv ≫ p) x = z
    simpa only [Iso.hom_inv_id_assoc] using hx
  · rintro _ ⟨q, rfl⟩
    rw [← he]
    apply hc
    change p (e.inv q) ∈ inc ⁻¹' Set.range c
    rw [← hRange]
    exact ⟨e.inv q, rfl⟩

private theorem Spec_germ_top_eq_algebraMap {R : CommRingCat.{u}} (Q : PrimeSpectrum R)
    (s : Γ(Spec R, ⊤)) :
    (Spec.stalkIso R Q).hom ((Spec R).presheaf.germ ⊤ Q trivial s) =
      algebraMap R (Localization.AtPrime Q.asIdeal) ((Scheme.ΓSpecIso R).hom s) := by
  obtain ⟨r, rfl⟩ := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.surjective s
  change (StructureSheaf.stalkIso R Q).symm (StructureSheaf.toStalk R Q r) =
    algebraMap R (Localization.AtPrime Q.asIdeal) ((Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv r))
  rw [show (Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv r) = r by simp]
  exact (StructureSheaf.stalkIso R Q).symm.commutes r

/-- Vanishing on the disjoint locus detects a section on every open of the
actual ordered triple if the three isospectral projections are flat. -/
theorem orderedUnionTriple_section_eq_zero_of_disjoint_germs
    (V : (Z).Opens) (s : Γ(Z, V))
    (hs : ∀ (z : Z) (hz : z ∈ V), z ∈ D → (Z).presheaf.germ V z hz s = 0) :
    s = 0 := by
  apply TopCat.Presheaf.section_ext (Z).sheaf V
  intro z hz
  change (Z).presheaf.germ V z hz s = (Z).presheaf.germ V z hz 0
  rw [map_zero]
  obtain ⟨A, hA, c, hc, ⟨q, hq⟩, hVc⟩ :=
    exists_orderedUnionTripleQuotientChart K hn hm h V z hz
  let : Nontrivial A := hA
  let : IsOpenImmersion c := hc
  let B := CommRingCat.of (A ⧸ orderedUnionTripleChartIdeal K hn hm h c)
  let f : Spec B ⟶ Z := orderedUnionTripleChartQuotientMap K hn hm h c
  have hr (y : Spec B) : f y ∈ V := hVc ⟨y, rfl⟩
  let h₀ : (⊤ : (Spec B).Opens) ≤ f ⁻¹ᵁ V := fun y _ ↦ hr y
  let t : Γ(Spec B, ⊤) := f.appLE V ⊤ h₀ s
  let x := (Scheme.ΓSpecIso B).hom t
  have hgerm (y : Spec B) :
      (Spec B).presheaf.germ ⊤ y trivial t = f.stalkMap y ((Z).presheaf.germ V (f y) (hr y) s) := by
    rw [f.germ_stalkMap_apply V y (hr y) s]
    change (Spec B).presheaf.germ ⊤ y trivial
      ((Spec B).presheaf.map (homOfLE h₀).op (f.app V s)) = _
    exact (Spec B).presheaf.germ_res_apply (homOfLE h₀) y trivial (f.app V s)
  have hx : x = 0 := by
    apply orderedUnionTripleChartQuotient_eq_zero_of_disjoint_germs K hn hm h c x
    intro y hy
    let z' : (Spec B : Scheme) := y
    have hzg : (Spec B).presheaf.germ ⊤ z' trivial t = 0 := by
      rw [hgerm z', hs _ (hr z') hy]
      exact map_zero (f.stalkMap z').hom
    change algebraMap B (Localization.AtPrime z'.asIdeal) x = 0
    calc
      _ = (Spec.stalkIso B z').hom ((Spec B).presheaf.germ ⊤ z' trivial t) :=
        (Spec_germ_top_eq_algebraMap z' t).symm
      _ = 0 := by rw [hzg]; exact map_zero (Spec.stalkIso B z').hom.hom
  have ht : t = 0 := by
    apply (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.injective
    exact hx.trans (map_zero (Scheme.ΓSpecIso B).hom.hom).symm
  change f q = z at hq
  subst z
  have hf : IsOpenImmersion f := by
    unfold f orderedUnionTripleChartQuotientMap
    infer_instance
  have : IsIso (f.stalkMap q) := (IsOpenImmersion.iff_isIso_stalkMap.mp hf).2 q
  apply (ConcreteCategory.bijective_of_isIso (f.stalkMap q)).1
  rw [← hgerm, ht, map_zero, map_zero]

end

end QtSelection.Geometry.MonomialChart.Atlas
