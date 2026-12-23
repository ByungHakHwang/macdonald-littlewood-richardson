import QtSelection.Geometry.Canonical.ExtOfBoundedProjectiveComplex

/-!
# Naturality of the derived model of a concentrated complex

The chosen identification with a complex supported in one degree is
normalized by cohomology in that degree. Its normalization makes it
natural for arbitrary cochain maps between concentrated complexes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CochainComplex

namespace QtSelection.Geometry.Canonical

universe w w' v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section Concentration

variable [HasDerivedCategory.{w} C]

/-- The chosen derived isomorphism of a concentrated complex induces the
canonical homology identification in its support degree. -/
@[reassoc]
theorem derivedIsoSingleOfConcentrated_homology (K : CochainComplex C ℤ)
    (i : ℤ) [K.IsGE i] [K.IsLE i] :
    (DerivedCategory.homologyFunctor C i).map (derivedIsoSingleOfConcentrated K i).hom ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C i).hom.app (K.homology i) =
    (DerivedCategory.homologyFunctorFactors C i).hom.app K := by
  let S := DerivedCategory.singleFunctor C i
  let H := DerivedCategory.homologyFunctor C i
  let α := DerivedCategory.singleFunctorCompHomologyFunctorIso C i
  let β := DerivedCategory.homologyFunctorFactors C i
  let h := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Q.obj K) i
  let A := Classical.choose h
  let e := (Classical.choose_spec h).some
  let eA : A ≅ K.homology i := α.symm.app A ≪≫ H.mapIso e.symm ≪≫ β.app K
  change H.map (e.hom ≫ S.map eA.hom) ≫ α.hom.app (K.homology i) = β.hom.app K
  rw [Functor.map_comp, Category.assoc]
  have hα := α.hom.naturality eA.hom
  change H.map (S.map eA.hom) ≫ α.hom.app (K.homology i) = α.hom.app A ≫ eA.hom at hα
  rw [hα]
  change H.map e.hom ≫ α.hom.app A ≫ α.inv.app A ≫ H.map e.inv ≫ β.hom.app K = β.hom.app K
  rw [Iso.hom_inv_id_app_assoc, ← H.map_comp_assoc, e.hom_inv_id, H.map_id, Category.id_comp]

private theorem homologyMap_injective_of_single (i : ℤ) {A B : C}
    {f g : (DerivedCategory.singleFunctor C i).obj A ⟶ (DerivedCategory.singleFunctor C i).obj B}
    (h : (DerivedCategory.homologyFunctor C i).map f = (DerivedCategory.homologyFunctor C i).map g) :
    f = g := by
  let S := DerivedCategory.singleFunctor C i
  let H := DerivedCategory.homologyFunctor C i
  let α := DerivedCategory.singleFunctorCompHomologyFunctorIso C i
  obtain ⟨f, rfl⟩ := S.map_surjective f
  obtain ⟨g, rfl⟩ := S.map_surjective g
  apply congrArg S.map
  apply (cancel_epi (α.hom.app A)).mp
  have hf := α.hom.naturality f
  have hg := α.hom.naturality g
  change H.map (S.map f) ≫ α.hom.app B = α.hom.app A ≫ f at hf
  change H.map (S.map g) ≫ α.hom.app B = α.hom.app A ≫ g at hg
  exact hf.symm.trans ((congrArg (· ≫ α.hom.app B) h).trans hg)

/-- A cochain map between concentrated complexes becomes its supported
cohomology map under the normalized derived identifications. -/
@[reassoc]
theorem derivedIsoSingleOfConcentrated_naturality (K L : CochainComplex C ℤ)
    (i : ℤ) [K.IsGE i] [K.IsLE i] [L.IsGE i] [L.IsLE i] (f : K ⟶ L) :
    DerivedCategory.Q.map f ≫ (derivedIsoSingleOfConcentrated L i).hom =
      (derivedIsoSingleOfConcentrated K i).hom ≫
        (DerivedCategory.singleFunctor C i).map (HomologicalComplex.homologyMap f i) := by
  let S := DerivedCategory.singleFunctor C i
  let H := DerivedCategory.homologyFunctor C i
  let α := DerivedCategory.singleFunctorCompHomologyFunctorIso C i
  let β := DerivedCategory.homologyFunctorFactors C i
  let eK := derivedIsoSingleOfConcentrated K i
  let eL := derivedIsoSingleOfConcentrated L i
  let F := DerivedCategory.Q.map f ≫ eL.hom
  let G := eK.hom ≫ S.map (HomologicalComplex.homologyMap f i)
  have h : H.map F = H.map G := by
    apply (cancel_mono (α.hom.app (L.homology i))).mp
    change H.map (DerivedCategory.Q.map f ≫ eL.hom) ≫ α.hom.app (L.homology i) =
      H.map (eK.hom ≫ S.map (HomologicalComplex.homologyMap f i)) ≫ α.hom.app (L.homology i)
    simp only [Functor.map_comp, Category.assoc]
    have hα := α.hom.naturality (HomologicalComplex.homologyMap f i)
    change H.map (S.map (HomologicalComplex.homologyMap f i)) ≫ α.hom.app (L.homology i) =
      α.hom.app (K.homology i) ≫ HomologicalComplex.homologyMap f i at hα
    rw [derivedIsoSingleOfConcentrated_homology L i, hα,
      derivedIsoSingleOfConcentrated_homology_assoc K i]
    exact β.hom.naturality f
  change F = G
  apply (cancel_epi eK.inv).mp
  apply homologyMap_injective_of_single i
  exact (H.map_comp eK.inv F).trans
    ((congrArg (H.map eK.inv ≫ ·) h).trans (H.map_comp eK.inv G).symm)

end Concentration

section HomComplex

open CochainComplex.HomComplex

variable (R : Type*) [Ring R] [Linear R C]
variable {K L : CochainComplex C ℤ} (f : K ⟶ L) (M : CochainComplex C ℤ)

/-- Actual linear Hom complexes are contravariant in their source. -/
def linearHomComplexPrecomp : linearHomComplex R L M ⟶ linearHomComplex R K M where
  f n := ModuleCat.ofHom
    { toFun := fun z => (Cochain.ofHom f).comp z (zero_add n)
      map_add' := fun z z' => (Cochain.ofHom f).comp_add z z' (zero_add n)
      map_smul' := fun r z => (Cochain.ofHom f).comp_smul r z (zero_add n) }
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact δ_ofHom_comp f z q

/-- The degreewise map is the original precomposition of cochains. -/
@[simp]
theorem linearHomComplexPrecomp_f_apply (n : ℤ) (z : Cochain L M n) :
    ((linearHomComplexPrecomp R f M).f n).hom z =
      (Cochain.ofHom f).comp z (zero_add n) := rfl

private def linearHomComplexPrecompData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n).map
        (linearHomComplexPrecomp R f M))
      (linearLeftHomologyData R L M n) (linearLeftHomologyData R K M n) := default

/-- The induced map on Hom-complex cohomology classes. -/
def cohomologyClassPrecomp (n : ℤ) : CohomologyClass L M n →ₗ[R] CohomologyClass K M n :=
  (linearHomComplexPrecompData R f M n).φH.hom

/-- Precomposition on cohomology maps a cocycle class to the class of the
original precomposition of cocycles. -/
@[simp]
theorem cohomologyClassPrecomp_mk (n : ℤ) (z : Cocycle L M n) :
    cohomologyClassPrecomp R f M n (.mk z) = .mk (z.precomp f) := by
  let h := linearLeftHomologyData R L M n
  let h' := linearLeftHomologyData R K M n
  let γ := linearHomComplexPrecompData R f M n
  have hc := congrArg (fun u : h.K ⟶ (linearHomComplex R K M).X n => u.hom z) γ.commi
  have hz : γ.φK.hom z = z.precomp f := Subtype.ext hc
  have hp := congrArg (fun u : h.K ⟶ h'.H => u.hom z) γ.commπ
  change cohomologyClassPrecomp R f M n (.mk z) = .mk (γ.φK.hom z) at hp
  exact hp.trans (congrArg CohomologyClass.mk hz)

/-- The actual homology map on linear Hom complexes agrees with the
precomposition map on cocycle classes. -/
theorem homologyLinearEquiv_precomp (n : ℤ) (z : (linearHomComplex R L M).homology n) :
    homologyLinearEquiv R K M n (HomologicalComplex.homologyMap (linearHomComplexPrecomp R f M) n z) =
      cohomologyClassPrecomp R f M n (homologyLinearEquiv R L M n z) :=
  congrArg (fun q : (linearHomComplex R L M).homology n ⟶ ModuleCat.of R (CohomologyClass K M n) => q.hom z)
    (linearHomComplexPrecompData R f M n).homologyMap_comm

variable [HasDerivedCategory.{w} C] in
/-- On K-projective sources, the derived class map carries actual
precomposition of cocycles to precomposition by the localized cochain map. -/
theorem homCohomologyClassDerivedLinearEquiv_precomp [K.IsKProjective] [L.IsKProjective]
    (n : ℤ) (z : CohomologyClass L M n) :
    homCohomologyClassDerivedLinearEquiv R K M n (cohomologyClassPrecomp R f M n z) =
      DerivedCategory.Q.map f ≫ homCohomologyClassDerivedLinearEquiv R L M n z := by
  obtain ⟨z, rfl⟩ := z.mk_surjective
  simp only [cohomologyClassPrecomp_mk, homCohomologyClassDerivedLinearEquiv_mk,
    Cocycle.equivHomShift_symm_precomp, ShiftedHom.map, Functor.map_comp, Category.assoc]

end HomComplex

section ExtComplex

open CochainComplex.HomComplex

variable (R : Type*) [Ring R] [Linear R C] [HasExt.{w'} C]

section Representations

variable [HasDerivedCategory.{w} C]

private theorem extLinearEquivOfBoundedProjectiveComplex_symm_hom
    (K : CochainComplex C ℤ) (d : ℤ) [K.IsStrictlyLE d] [∀ j : ℤ, Projective (K.X j)]
    [K.IsKProjective] (A B : C) (n : ℕ)
    (e : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor C 0).obj A)
    (x : CohomologyClass K ((singleFunctor C 0).obj B) n) :
    ((extLinearEquivOfBoundedProjectiveComplex R K d A B n e).symm x).hom =
      e.inv ≫ homCohomologyClassDerivedLinearEquiv R K ((singleFunctor C 0).obj B) n x ≫
        ((CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ C 0).app B)).inv := by
  let eB := (CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ C 0).app B)
  let q := homCohomologyClassDerivedLinearEquiv R K ((singleFunctor C 0).obj B) n x
  change (Ext.homLinearEquiv (R := R))
    ((Ext.homLinearEquiv (R := R)).symm ((Linear.homCongr R e.symm eB).symm q)) = _
  rw [LinearEquiv.apply_symm_apply, Linear.homCongr_symm_apply]
  rfl

private theorem extLinearEquivOfBoundedProjectiveComplex_symm_precomp
    (K L : CochainComplex C ℤ) (dK dL : ℤ) [K.IsStrictlyLE dK] [L.IsStrictlyLE dL]
    [∀ j : ℤ, Projective (K.X j)] [∀ j : ℤ, Projective (L.X j)]
    (A A' B : C) (n : ℕ)
    (eK : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor C 0).obj A)
    (eL : DerivedCategory.Q.obj L ≅ (DerivedCategory.singleFunctor C 0).obj A')
    (f : K ⟶ L) (g : A ⟶ A')
    (h : DerivedCategory.Q.map f ≫ eL.hom = eK.hom ≫ (DerivedCategory.singleFunctor C 0).map g)
    (x : CohomologyClass L ((singleFunctor C 0).obj B) n) :
    (extLinearEquivOfBoundedProjectiveComplex R K dK A B n eK).symm
        (cohomologyClassPrecomp R f ((singleFunctor C 0).obj B) n x) =
      (Ext.mk₀ g).comp ((extLinearEquivOfBoundedProjectiveComplex R L dL A' B n eL).symm x) (zero_add n) := by
  let : K.IsKProjective := CochainComplex.isKProjective_of_projective K dK
  let : L.IsKProjective := CochainComplex.isKProjective_of_projective L dL
  have h' : eK.inv ≫ DerivedCategory.Q.map f = (DerivedCategory.singleFunctor C 0).map g ≫ eL.inv := by
    apply (cancel_mono eL.hom).mp
    simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  apply Ext.ext
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    extLinearEquivOfBoundedProjectiveComplex_symm_hom,
    homCohomologyClassDerivedLinearEquiv_precomp, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))

/-- A compatible cochain map between bounded projective representatives
intertwines Ext precomposition with actual cocycle-class precomposition. -/
theorem extLinearEquivOfBoundedProjectiveComplex_precomp
    (K L : CochainComplex C ℤ) (dK dL : ℤ) [K.IsStrictlyLE dK] [L.IsStrictlyLE dL]
    [∀ j : ℤ, Projective (K.X j)] [∀ j : ℤ, Projective (L.X j)]
    (A A' B : C) (n : ℕ)
    (eK : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor C 0).obj A)
    (eL : DerivedCategory.Q.obj L ≅ (DerivedCategory.singleFunctor C 0).obj A')
    (f : K ⟶ L) (g : A ⟶ A')
    (h : DerivedCategory.Q.map f ≫ eL.hom = eK.hom ≫ (DerivedCategory.singleFunctor C 0).map g)
    (x : Ext A' B n) :
    extLinearEquivOfBoundedProjectiveComplex R K dK A B n eK ((Ext.mk₀ g).comp x (zero_add n)) =
      cohomologyClassPrecomp R f ((singleFunctor C 0).obj B) n
        (extLinearEquivOfBoundedProjectiveComplex R L dL A' B n eL x) := by
  let E := extLinearEquivOfBoundedProjectiveComplex R K dK A B n eK
  let E' := extLinearEquivOfBoundedProjectiveComplex R L dL A' B n eL
  apply E.symm.injective
  change E.symm (E ((Ext.mk₀ g).comp x (zero_add n))) =
    E.symm (cohomologyClassPrecomp R f ((singleFunctor C 0).obj B) n (E' x))
  rw [E.symm_apply_apply,
    extLinearEquivOfBoundedProjectiveComplex_symm_precomp R K L dK dL A A' B n eK eL f g h]
  exact congrArg (fun y => (Ext.mk₀ g).comp y (zero_add n)) (E'.symm_apply_apply x).symm

end Representations

/-- Ext precomposition intertwines the actual homology map on the linear
Hom complexes for bounded projective representatives concentrated in degree zero. -/
theorem extLinearEquivOfBoundedProjectiveConcentration_precomp
    (K L : CochainComplex C ℤ) (dK dL : ℤ) [K.IsStrictlyLE dK] [L.IsStrictlyLE dL]
    [∀ j : ℤ, Projective (K.X j)] [∀ j : ℤ, Projective (L.X j)]
    [K.IsGE 0] [K.IsLE 0] [L.IsGE 0] [L.IsLE 0]
    (A A' B : C) (n : ℕ) (hK : K.homology 0 ≅ A) (hL : L.homology 0 ≅ A')
    (f : K ⟶ L) (g : A ⟶ A')
    (h : HomologicalComplex.homologyMap f 0 ≫ hL.hom = hK.hom ≫ g) (x : Ext A' B n) :
    extLinearEquivOfBoundedProjectiveConcentration R K dK A B n hK ((Ext.mk₀ g).comp x (zero_add n)) =
      HomologicalComplex.homologyMap (linearHomComplexPrecomp R f ((singleFunctor C 0).obj B)) n
        (extLinearEquivOfBoundedProjectiveConcentration R L dL A' B n hL x) := by
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  let S := DerivedCategory.singleFunctor C 0
  let M := (singleFunctor C 0).obj B
  let eK := derivedIsoSingleOfConcentrated K 0 ≪≫ S.mapIso hK
  let eL := derivedIsoSingleOfConcentrated L 0 ≪≫ S.mapIso hL
  have he : DerivedCategory.Q.map f ≫ eL.hom = eK.hom ≫ S.map g := by
    change DerivedCategory.Q.map f ≫ (derivedIsoSingleOfConcentrated L 0).hom ≫ S.map hL.hom =
      ((derivedIsoSingleOfConcentrated K 0).hom ≫ S.map hK.hom) ≫ S.map g
    rw [derivedIsoSingleOfConcentrated_naturality_assoc, Category.assoc,
      ← Functor.map_comp, h, Functor.map_comp]
  let E := extLinearEquivOfBoundedProjectiveComplex R K dK A B n eK
  let E' := extLinearEquivOfBoundedProjectiveComplex R L dL A' B n eL
  let H := homologyLinearEquiv R K M n
  let H' := homologyLinearEquiv R L M n
  change H.symm (E ((Ext.mk₀ g).comp x (zero_add n))) =
    HomologicalComplex.homologyMap (linearHomComplexPrecomp R f M) n (H'.symm (E' x))
  apply H.injective
  rw [H.apply_symm_apply]
  have hn := homologyLinearEquiv_precomp R f M n (H'.symm (E' x))
  change H (HomologicalComplex.homologyMap (linearHomComplexPrecomp R f M) n (H'.symm (E' x))) =
    cohomologyClassPrecomp R f M n (H' (H'.symm (E' x))) at hn
  rw [H'.apply_symm_apply] at hn
  exact (extLinearEquivOfBoundedProjectiveComplex_precomp R K L dK dL A A' B n eK eL f g he x).trans hn.symm

end ExtComplex

end QtSelection.Geometry.Canonical
