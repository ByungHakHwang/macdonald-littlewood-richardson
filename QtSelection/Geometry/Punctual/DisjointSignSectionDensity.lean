import QtSelection.Geometry.Punctual.OrderedTripleSchematicDensity

/-!
# Detecting sign-section vanishing from the disjoint locus
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Z" => orderedUnionTriple K hn hm h

private theorem Spec_germ_top_localization {S : CommRingCat.{u}} (q : PrimeSpectrum S) (a : S) :
    (Spec.stalkIso S q).hom
      ((Spec S).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso S).inv a)) =
      algebraMap S (Localization.AtPrime q.asIdeal) a := by
  change (StructureSheaf.stalkIso S q).symm (StructureSheaf.toStalk S q a) = _
  exact (StructureSheaf.stalkIso S q).symm.commutes a

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

private theorem chart_numerator_eq_zero_of_disjoint_germs
    (Q : Type u) [CommRing Q] (j : Spec (CommRingCat.of Q) ⟶ Z) [IsOpenImmersion j] (z : Q)
    (hZero : ∀ q : PrimeSpectrum Q,
      j q ∈ orderedUnionTripleDisjointInputOpen K hn hm h →
      ∃ a ∉ q.asIdeal, ∃ k : ℕ, a ^ k * z = 0) : z = 0 := by
  let V : (Z).Opens := j ''ᵁ ⊤
  let t : Γ(Spec (CommRingCat.of Q), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of Q)).inv z
  let w : Γ(Z, V) := (j.appIso ⊤).inv t
  have hW : w = 0 := by
    apply orderedUnionTriple_section_eq_zero_of_disjoint_germs K hn hm h V w
    intro y hy hDisjoint
    obtain ⟨q, hq, rfl⟩ := hy
    have hyq : j q ∈ V := ⟨q, hq, rfl⟩
    have hWit : (Spec (CommRingCat.of Q)).presheaf.germ ⊤ q trivial t = 0 := by
      apply (Spec.stalkIso (CommRingCat.of Q) q).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      change (Spec.stalkIso (CommRingCat.of Q) q).hom ((Spec (CommRingCat.of Q)).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso (CommRingCat.of Q)).inv z)) = 0
      rw [Spec_germ_top_localization]
      obtain ⟨a, ha, k, hk⟩ := hZero q hDisjoint
      let loc := algebraMap Q (Localization.AtPrime q.asIdeal)
      have hUnit := IsLocalization.map_units (M := q.asIdeal.primeCompl)
        (Localization.AtPrime q.asIdeal) (⟨a, ha⟩ : q.asIdeal.primeCompl)
      have hMul := congrArg loc hk
      rw [map_mul, map_pow, map_zero] at hMul
      exact (hUnit.pow k).mul_left_cancel (by simpa only [mul_zero] using hMul)
    let hV : (⊤ : (Spec (CommRingCat.of Q)).Opens) ≤ j ⁻¹ᵁ V := (j.preimage_image_eq ⊤).ge
    have hj : j.appLE V ⊤ hV w = t := by
      rw [← j.appIso_hom' ⊤]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (j.appIso ⊤).inv_hom_id) t
    have hCompare : (Spec (CommRingCat.of Q)).presheaf.germ ⊤ q trivial t =
        j.stalkMap q ((Z).presheaf.germ V (j q) hyq w) := by
      rw [← hj, j.germ_stalkMap_apply V q hyq w]
      change (Spec (CommRingCat.of Q)).presheaf.germ ⊤ q trivial
          ((Spec (CommRingCat.of Q)).presheaf.map (homOfLE hV).op (j.app V w)) = _
      exact (Spec (CommRingCat.of Q)).presheaf.germ_res_apply (homOfLE hV) q trivial (j.app V w)
    have : IsIso (j.stalkMap q) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 q
    apply (ConcreteCategory.bijective_of_isIso (j.stalkMap q)).1
    change j.stalkMap q ((Z).presheaf.germ V (j q) hyq w) = j.stalkMap q 0
    rw [← hCompare, hWit, map_zero]
  have ht : t = 0 := by
    apply (j.appIso ⊤).symm.commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    exact hW
  apply (Scheme.ΓSpecIso (CommRingCat.of Q)).symm.commRingCatIsoToRingEquiv.injective
  rw [map_zero]
  exact ht

/-- On an affine open of the ordered triple, a scalar multiple that vanishes
in a covering family of disjoint principal localizations vanishes globally. -/
theorem orderedUnionTriple_affine_product_eq_zero_of_disjointLocalizations
    {S Q : Type u} [CommRing S] [CommRing Q] (j : Spec (CommRingCat.of Q) ⟶ Z) [IsOpenImmersion j]
    (f : S →+* Q) (w : Q) (J : Ideal S) (hAnn : ∀ a ∈ J, f a * w = 0) (r : S)
    (hLocal : ∀ q : PrimeSpectrum Q, j q ∈ orderedUnionTripleDisjointInputOpen K hn hm h →
      ∃ s : S, f s ∉ q.asIdeal ∧ algebraMap S (Localization.Away s) r ∈
        J.map (algebraMap S (Localization.Away s))) :
    f r * w = 0 := by
  apply chart_numerator_eq_zero_of_disjoint_germs K hn hm h Q j (f r * w)
  intro q hq
  obtain ⟨s, hs, hr⟩ := hLocal q hq
  refine ⟨f s, hs, ?_⟩
  obtain ⟨s', hs', hsMul⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers s) (S := Localization.Away s) J r).mp hr
  obtain ⟨k, rfl⟩ := hs'
  refine ⟨k, ?_⟩
  rw [← mul_assoc, ← map_pow, ← map_mul]
  exact hAnn _ hsMul

end QtSelection.Geometry.MonomialChart.Atlas
