import QtSelection.Geometry.Cohomology.AffineComplementDepth
import QtSelection.Geometry.Cohomology.AffineRegularPairSections
import QtSelection.Geometry.Cohomology.StructureDirectImage

/-!
# Structure sections across a complement of depth at least two
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingTheory.Sequence
open scoped Pointwise

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : Scheme.{u}} {U W : X.Opens}

/-- A pointwise depth-two bound over an affine open gives unique extension
of structure sections across its closed complement. -/
theorem bijective_restrict_sections_of_affineOpen_complement_depth
    (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] (hWU : W ≤ U)
    (hDepth : ∀ p : PrimeSpectrum Γ(X, U), hU.fromSpec p ∉ W →
      (2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal Γ(X, U)))) :
    Function.Bijective (X.presheaf.map (homOfLE hWU).op) := by
  have hc : IsCompact (W : Set X) := by
    have he : hU.fromSpec ''ᵁ hU.fromSpec ⁻¹ᵁ W = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_eq_right.mpr hWU]
    rw [← he]
    exact (NoetherianSpace.isCompact
      (hU.fromSpec ⁻¹ᵁ W : Set (Spec Γ(X, U)))).image hU.fromSpec.continuous
  obtain ⟨n, g, hg⟩ := exists_finite_principalCover_of_isCompact hU hWU hc
  let I := Ideal.span (Set.range g)
  by_cases htop : I = ⊤
  · have hEq : W = U := hg.symm.trans (by
      simpa only [iSup_range'] using (hU.iSup_basicOpen_eq_self_iff (s := Set.range g)).2 htop)
    have he : homOfLE hWU = eqToHom hEq := Subsingleton.elim _ _
    rw [he]
    exact ConcreteCategory.bijective_of_isIso _
  · have hI : I • (⊤ : Submodule Γ(X, U) Γ(X, U)) < ⊤ := by
      change I • (⊤ : Ideal Γ(X, U)) < ⊤
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact lt_top_iff_ne_top.mpr htop
    have hDepthI (p : Ideal Γ(X, U)) [hp : p.IsPrime] (hSpan : I ≤ p) :
        (2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p)
          (LocalizedModule.AtPrime p Γ(X, U))) := by
      let q : PrimeSpectrum Γ(X, U) := ⟨p, hp⟩
      apply hDepth q
      intro hq
      rw [← hg, Opens.mem_iSup] at hq
      obtain ⟨i, hi⟩ := hq
      change q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (g i) at hi
      rw [hU.fromSpec_preimage_basicOpen] at hi
      exact (PrimeSpectrum.mem_basicOpen _ q).mp hi (hSpan (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨rs, hlen, hmem, hreg⟩ :=
      QtSelection.Algebra.exists_regular_list_of_primeLocalDepth_ge_of_smulTop_lt_top I hI 2 hDepthI
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
    obtain ⟨hx, hy⟩ := (isWeaklyRegular_cons_iff Γ(X, U) x [y]).mp hreg.toIsWeaklyRegular
    have hy' : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {x}) y) := by
      rw [isWeaklyRegular_singleton_iff] at hy
      have hq : (x • (⊤ : Submodule Γ(X, U) Γ(X, U))) = Ideal.span {x} := by
        rw [← Submodule.ideal_span_singleton_smul]
        change (Ideal.span {x} : Ideal Γ(X, U)) • (⊤ : Ideal Γ(X, U)) = _
        rw [Ideal.smul_eq_mul, Ideal.mul_top]
      have hEq := (Submodule.quotEquivOfEq _ _ hq).isSMulRegular_congr y
      have h := hEq.mp hy
      change Function.Injective (fun z : Γ(X, U) ⧸ Ideal.span {x} ↦ _ * z)
      simpa only [IsSMulRegular, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using h
    let q : Fin 2 ⊕ Fin n → Γ(X, U) :=
      Sum.elim (Fin.cases x (fun _ ↦ y)) g
    have hSub (a : Γ(X, U)) (ha : a ∈ I) : X.basicOpen a ≤ W := by
      intro z hz
      have hzU : z ∈ U := X.basicOpen_le a hz
      have hzRange : z ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hzU
      obtain ⟨p, hpz⟩ := hzRange
      by_contra hw
      have hspan : I ≤ p.asIdeal := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        by_contra hi
        apply hw
        rw [← hg, Opens.mem_iSup]
        refine ⟨i, ?_⟩
        rw [← hpz]
        change p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (g i)
        rw [hU.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen _ p).mpr hi
      have hpa : p ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a := by
        change hU.fromSpec p ∈ X.basicOpen a
        rw [hpz]
        exact hz
      rw [hU.fromSpec_preimage_basicOpen] at hpa
      exact (PrimeSpectrum.mem_basicOpen _ p).mp hpa (hspan ha)
    have hcover : (⨆ i, X.basicOpen (q i)) = W := by
      apply le_antisymm
      · apply iSup_le
        rintro (i | i)
        · exact Fin.cases (hSub x (hmem x (by simp))) (fun _ ↦ hSub y (hmem y (by simp))) i
        · exact (le_iSup (fun j ↦ X.basicOpen (g j)) i).trans hg.le
      · rw [← hg]
        exact iSup_le fun i ↦ le_iSup (fun j ↦ X.basicOpen (q j)) (Sum.inr i)
    exact bijective_restrict_sections_of_affine_principal_cover_regular_pair X hU q
      (Sum.inl 0) (Sum.inl 1) ⟨hx.isLeftRegular, by
        change IsRightRegular x
        intro a b hab
        exact hx.isLeftRegular (by simpa only [mul_comm x] using hab)⟩ hy' W hcover hWU

/-- A depth-two bound along a closed complement makes the unit of ordinary
open restriction and pushforward an isomorphism on the structure module. -/
theorem isIso_openStructureRestrictionUnit_of_complement_depth
    [IsLocallyNoetherian X] (W : X.Opens)
    (hDepth : ∀ (U : X.Opens) (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)),
      hU.fromSpec p ∉ W →
      (2 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal Γ(X, U)))) :
    IsIso ((Scheme.Modules.restrictAdjunction W.ι).unit.app (structureModule X)) := by
  let T := SheafOfModules.toSheaf X.ringCatSheaf
  let f := (Scheme.Modules.restrictAdjunction W.ι).unit.app (structureModule X)
  have hb : Opens.IsBasis (Set.range (fun U : X.affineOpens ↦ U.val)) := by
    rw [Subtype.range_coe_subtype]
    exact X.isBasis_affineOpens
  have hf : IsIso (T.map f) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro U
    change IsIso (f.app U.val)
    change IsIso ((structureModule X).presheaf.map (homOfLE (W.ι.image_preimage_le U.val)).op)
    obtain ⟨V, hV⟩ := U
    change IsAffineOpen V at hV
    let : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
    let : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
    apply (ConcreteCategory.isIso_iff_bijective _).2
    have hEq : W.ι ''ᵁ W.ι ⁻¹ᵁ V = W ⊓ V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    let eq : W.ι ''ᵁ W.ι ⁻¹ᵁ V ⟶ W ⊓ V := homOfLE hEq.le
    have hBij := bijective_restrict_sections_of_affineOpen_complement_depth hV
      (W := W ⊓ V) inf_le_right (fun p hp ↦ hDepth V hV p (fun hw ↦ hp
        ⟨hw, hV.opensRange_fromSpec.le ⟨p, rfl⟩⟩))
    have hBij' : Function.Bijective (X.presheaf.map eq.op) := by
      change Function.Bijective (X.presheaf.map (eqToHom hEq).op)
      exact ConcreteCategory.bijective_of_isIso _
    have hi : (homOfLE (W.ι.image_preimage_le V)).op =
        (homOfLE (inf_le_right : W ⊓ V ≤ V)).op ≫ eq.op := Subsingleton.elim _ _
    have hBijRestrict : Function.Bijective (X.presheaf.map (homOfLE (W.ι.image_preimage_le V)).op) := by
      rw [hi, Functor.map_comp]
      exact hBij'.comp hBij
    exact hBijRestrict
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  let P := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  have hMap : IsIso (P.map (T.map f)) := P.map_isIso _
  exact (NatTrans.isIso_iff_isIso_app _).mp hMap (op U)

end QtSelection.Geometry.Cohomology
