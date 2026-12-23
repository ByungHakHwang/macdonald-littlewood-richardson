import QtSelection.Geometry.Canonical.SchemeModuleInternalHomStalkTransport
import QtSelection.Geometry.Canonical.SchemeModuleStalkExtNaturality

/-!
# Target-frame naturality of native stalk Ext
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex
open CochainComplex.HomComplex HomologicalComplex

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}}

/-- Postcomposition on the target commutes with precomposition on the source. -/
theorem schemeModuleInternalHomPostcomp_precomp {M P N N' : X.Modules}
    (f : P ⟶ M) (g : N ⟶ N') :
    schemeModuleInternalHomPostcomp (M := M) g ≫ schemeModuleInternalHomPrecomp (N := N') f =
      schemeModuleInternalHomPrecomp (N := N) f ≫ schemeModuleInternalHomPostcomp (M := P) g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply PresheafOfModules.InternalHom.naturalFamilies_ext
  intro V i m
  rfl

/-- A map of target sheaves acts by postcomposition on the reflected internal Hom complex. -/
def schemeModuleReflectedInternalHomPostcompMap (K : CochainComplex X.Modules ℤ)
    {N N' : X.Modules} (g : N ⟶ N') :
    schemeModuleReflectedInternalHom K N ⟶ schemeModuleReflectedInternalHom K N' :=
  CochainComplex.ofHom (fun _ ↦ schemeModuleInternalHomPostcomp g) (fun i ↦ by
    change schemeModuleInternalHomPostcomp g ≫ (schemeModuleReflectedInternalHom K N').d i (i + 1) =
      (schemeModuleReflectedInternalHom K N).d i (i + 1) ≫ schemeModuleInternalHomPostcomp g
    rw [schemeModuleReflectedInternalHom_d, schemeModuleReflectedInternalHom_d]
    exact schemeModuleInternalHomPostcomp_precomp (K.d (-(i + 1)) (-i)) g)

@[simp] theorem schemeModuleReflectedInternalHomPostcompMap_f (K : CochainComplex X.Modules ℤ)
    {N N' : X.Modules} (g : N ⟶ N') (i : ℤ) :
    (schemeModuleReflectedInternalHomPostcompMap K g).f i =
      schemeModuleInternalHomPostcomp (M := K.X (-i)) g := rfl

/-- An isomorphism of coefficient lines induces the actual postcomposition
isomorphism of the two dual complexes. -/
def schemeModuleReflectedInternalHomPostcompIso (K : CochainComplex X.Modules ℤ)
    {N N' : X.Modules} (e : N ≅ N') :
    schemeModuleReflectedInternalHom K N ≅ schemeModuleReflectedInternalHom K N' := by
  let g := schemeModuleReflectedInternalHomPostcompMap K e.hom
  letI (i : ℤ) : IsIso (g.f i) :=
    inferInstanceAs (IsIso ((schemeModuleInternalHomTargetFunctor (K.X (-i))).map e.hom))
  letI : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  exact asIso g

/-- Changing the target line commutes with precomposition by a map of
resolutions. -/
@[reassoc]
theorem schemeModuleReflectedInternalHomPostcompIso_precomp
    {K L : CochainComplex X.Modules ℤ} {N N' : X.Modules} (e : N ≅ N') (f : K ⟶ L) :
    schemeModuleReflectedInternalHomMap f N ≫ (schemeModuleReflectedInternalHomPostcompIso K e).hom =
      (schemeModuleReflectedInternalHomPostcompIso L e).hom ≫ schemeModuleReflectedInternalHomMap f N' := by
  ext i : 1
  exact (schemeModuleInternalHomPostcomp_precomp (f.f (-i)) e.hom).symm

/-- The comparison of the two target lines commutes with the induced
precomposition map on dual cohomology. -/
theorem schemeModuleReflectedInternalHomPostcompIso_homology_precomp
    {K L : CochainComplex X.Modules ℤ} {N N' : X.Modules} (e : N ≅ N') (f : K ⟶ L) (n : ℤ) :
    homologyMap (schemeModuleReflectedInternalHomMap f N) n ≫
        (homologyMapIso (schemeModuleReflectedInternalHomPostcompIso K e) n).hom =
      (homologyMapIso (schemeModuleReflectedInternalHomPostcompIso L e) n).hom ≫
        homologyMap (schemeModuleReflectedInternalHomMap f N') n := by
  change homologyMap (schemeModuleReflectedInternalHomMap f N) n ≫
      homologyMap (schemeModuleReflectedInternalHomPostcompIso K e).hom n =
    homologyMap (schemeModuleReflectedInternalHomPostcompIso L e).hom n ≫
      homologyMap (schemeModuleReflectedInternalHomMap f N') n
  rw [← homologyMap_comp, ← homologyMap_comp, schemeModuleReflectedInternalHomPostcompIso_precomp]

/-- Transport a natural top-cohomology comparison across a coefficient-line isomorphism. -/
theorem schemeModuleReflectedInternalHomPostcompIso_topDual_precomp
    (K : CochainComplex X.Modules ℤ) {N N' J : X.Modules} (e : N ≅ N') (n : ℤ)
    (d : (schemeModuleReflectedInternalHom K N').homology n ≅ J)
    (v : K ⟶ K) (φ : J ⟶ J)
    (h : homologyMap (schemeModuleReflectedInternalHomMap v N') n ≫ d.hom = d.hom ≫ φ) :
    homologyMap (schemeModuleReflectedInternalHomMap v N) n ≫
        (homologyMapIso (schemeModuleReflectedInternalHomPostcompIso K e) n ≪≫ d).hom =
      (homologyMapIso (schemeModuleReflectedInternalHomPostcompIso K e) n ≪≫ d).hom ≫ φ :=
  ((CommSq.mk (schemeModuleReflectedInternalHomPostcompIso_homology_precomp e v n)).vert_comp (CommSq.mk h)).w

end QtSelection.Geometry.Canonical
